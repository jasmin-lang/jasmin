open Utils
open Arch_decl
open Arch_extra
open Prog

type 'a callstyle =
  | StackDirect
    (* call instruction push the return address on top of the stack *)
  | ByReg of { call : 'a option; return : bool }
    (* call instruction store the return address on a register,
       - call: (Some r) means that the register is forced to be r
       - return:
         + true means that the register is also used for the return
         + false means that there is no constraint (stack is also ok) *)

(* TODO: check that we cannot use sth already defined on the Coq side *)

module type Core_arch = sig
  type reg
  type regx
  type xreg
  type rflag
  type cond
  type asm_op
  type extra_op

  val asm_e : (reg, regx, xreg, rflag, cond, asm_op, extra_op) asm_extra
  val aparams : (reg, regx, xreg, rflag, cond, asm_op, extra_op) Arch_params.architecture_params
  val call_conv : (reg, regx, xreg, rflag, cond) calling_convention
  val alloc_stack_need_extra : Z.t -> bool

  val not_saved_stack : var list

  val pp_asm : Format.formatter -> (reg, regx, xreg, rflag, cond, asm_op) Arch_decl.asm_prog -> unit

  val callstyle : reg callstyle

  (* Registers that a linker-inserted veneer (a long-branch thunk) may
     destroy on its way to the callee. A veneer is only needed when a call
     and its target may end up far apart, which under -function-sections is
     the case for every call internal to a compilation unit, so those
     registers must then be free across such a call. *)
  val veneer_registers : reg list

  (* Minimal alignment of every stack frame. Frame sizes are rounded up to
     the frame's alignment (see [stack_frame_allocation_size]), so this
     bounds the alignment the stack pointer keeps across calls. Armv7-M
     forces stack-pointer writes to 4-byte alignment (Arm v7-M Architecture
     Reference Manual, B1.5.7); the other architectures have no requirement
     beyond the one of the stack slots themselves. *)
  val sp_min_align : Wsize.wsize

  (* Widest store the architecture can perform in one instruction. Used to
     cap the default stack-zeroization clear step when [sp_min_align]
     raises the frame alignment beyond it. *)
  val max_store_size : Wsize.wsize

  val known_implicits : (Name.t * string) list

  val is_ct_asm_op : asm_op -> bool
  val is_ct_asm_extra : extra_op -> bool

  (* Why the processor does not have the instruction, if it does not *)
  val unavailable_asm_op : asm_op -> string option

  (* Why the processor does not have the instructions the extra operator is
     compiled to, if it does not *)
  val unavailable_extra_op : extra_op -> string option

  (* Why the processor does not have the instructions the SLH operator is
     compiled to, if it does not *)
  val unavailable_slh_op : Slh_ops.slh_op -> string option

  val internal_call_conv : (reg, regx, xreg, rflag, cond) internal_calling_convention
end

module type Arch = sig
  include Core_arch

  type extended_op_gen = (asm_op, extra_op) Arch_extra.extended_op_gen
  type extended_op = (reg, regx, xreg, rflag, cond, asm_op, extra_op) Arch_extra.extended_op

  val reg_size : Wsize.wsize
  val pointer_data : Wsize.wsize
  val msf_size : Wsize.wsize
  val rip : var

  val asmOp      : extended_op_gen Sopn.asmOp
  val asmOp_sopn : extended_op_gen Sopn.sopn Sopn.asmOp

  val reg_vars  : var list
  val regx_vars : var list
  val xreg_vars : var list
  val flag_vars : var list
  val argument_vars : var list
  val xmm_argument_vars : var list
  val ret_vars : var list
  val xmm_ret_vars : var list
  val allocatable_vars : var list
  val extra_allocatable_vars : var list
  val xmm_allocatable_vars : var list
  val callee_save_vars : var list
  val not_saved_stack : var list
  val rsp_var : var
  val all_registers : var list
  val syscall_kill : Sv.t

  (* [veneer_registers], as variables: destroyed between a call internal to
     the unit and its callee when the two may be placed in different
     sections.  Used by the register allocator only; the verified pipeline is
     given [veneer_registers] itself and derives the set from it (see
     asm_gen.veneer_i). *)
  val veneer_kill : Sv.t

  val callstyle : var callstyle

  val arch_info : extended_op arch_info

  val is_ct_sopn : ?doit:bool -> extended_op -> bool

  val internal_call_conv : (var, var, var, var, cond) internal_calling_convention
end

module Arch_from_Core_arch (A : Core_arch) :
  Arch
    with type reg = A.reg
     and type regx = A.regx
     and type xreg = A.xreg
     and type rflag = A.rflag
     and type cond = A.cond
     and type asm_op = A.asm_op
     and type extra_op = A.extra_op = struct
  include A

  type extended_op_gen = (asm_op, extra_op) Arch_extra.extended_op_gen

  type extended_op = (reg, regx, xreg, rflag, cond, asm_op, extra_op) Arch_extra.extended_op

  let arch_decl = A.asm_e._asm._arch_decl
  let reg_size = arch_decl.reg_size
  let pointer_data = arch_pd A.asm_e._asm._arch_decl
  let msf_size = arch_msfsz A.asm_e._asm._arch_decl

  let atoI = A.asm_e._atoI
  (* not sure it is the best place to define [rip], but we need to know [reg_size] *)
  let rip = V.mk "RIP" (Reg (Normal, Direct)) (tu reg_size) L._dummy []

  let asmOp = Arch_extra.asm_opI A.asm_e
  let asmOp_sopn = Sopn.asmOp_sopn pointer_data msf_size asmOp

  let var_of_reg (r:reg) : var = atoI.toI_r.to_ident r

  let reg_vars : var list = List.map var_of_reg arch_decl.toS_r._finC.cenum

  let var_of_regx (r:regx) : var = atoI.toI_rx.to_ident r

  let regx_vars : var list = List.map var_of_regx arch_decl.toS_rx._finC.cenum

  let var_of_xreg (r:xreg) : var = atoI.toI_x.to_ident r

  let xreg_vars : var list = List.map var_of_xreg arch_decl.toS_x._finC.cenum

  let var_of_flag (f:rflag) : var = atoI.toI_f.to_ident f

  let flag_vars : var list = List.map var_of_flag  arch_decl.toS_f._finC.cenum

  let callee_save = call_conv.callee_saved

  (* Remark the order is very important this register allocation use this list to
     allocate register. The lasts in the list are taken only when needed.
     So it is better to have callee_saved at the end *)

  let callee_save_reg  = List.filter_map (Arch_decl.get_ARReg arch_decl) callee_save
  let callee_save_regx = List.filter_map (Arch_decl.get_ARegX arch_decl) callee_save
  let callee_save_xreg = List.filter_map (Arch_decl.get_AXReg arch_decl) callee_save

  let rsp = arch_decl.ad_rsp

  let mk_allocatable regs callee_save =
     List.filter (fun r -> not (List.mem r callee_save)) regs
     @
     callee_save

  let allocatable =
    let good_order = mk_allocatable (Arch_decl.registers arch_decl) callee_save_reg in
    (* be sure that rsp is not used *)
    List.filter (fun r -> r <> rsp) good_order

  let extra_allocatable =
    mk_allocatable (Arch_decl.registerxs arch_decl) callee_save_regx

  let xmm_allocatable =
    mk_allocatable (Arch_decl.xregisters arch_decl) callee_save_xreg

  let arguments = call_conv.call_reg_args

  let xmm_arguments = call_conv.call_xreg_args

  let ret = call_conv.call_reg_ret

  let xmm_ret = call_conv.call_xreg_ret


  let argument_vars =
    List.map var_of_reg arguments

  let xmm_argument_vars =
    List.map var_of_xreg xmm_arguments

  let ret_vars =
    List.map var_of_reg ret

  let xmm_ret_vars =
    List.map var_of_xreg xmm_ret

  let allocatable_vars =
    List.map var_of_reg allocatable

  let extra_allocatable_vars =
    List.map var_of_regx extra_allocatable

  let xmm_allocatable_vars =
    List.map var_of_xreg xmm_allocatable

  let var_of_typed = function
    | ARReg r -> var_of_reg  r
    | ARegX r -> var_of_regx r
    | AXReg r -> var_of_xreg r
    | ABReg r -> var_of_flag r

  let callee_save_vars = List.map var_of_typed callee_save

  let rsp_var = var_of_reg rsp

  let all_registers = reg_vars @ regx_vars @ xreg_vars @ flag_vars

  let syscall_kill =
    let preserved = List.map var_of_typed call_conv.syscall_preserved in
    Sv.diff (Sv.of_list all_registers) (Sv.of_list preserved)

  let veneer_kill = Sv.of_list (List.map var_of_reg A.veneer_registers)

  let callstyle =
    match A.callstyle with
    | StackDirect -> StackDirect
    | ByReg { call; return } -> ByReg { call = Option.map var_of_reg call; return }

  let zero_extend_op (op : extended_op) ws =
    match op with
    | Arch_extra.BaseOp(None, op') ->
        let o = Arch_extra.BaseOp(Some ws, op') in
        if (asmOp.asm_op_instr o).i_valid then Some o
        else None
    | _ -> None

  let arch_info = {
      pd = reg_size;
      asmOp = asmOp_sopn;
      zero_extend_op;
      unavailable_op =
        (function
        | Arch_extra.BaseOp (_, o) -> unavailable_asm_op o
        | Arch_extra.ExtOp e as o ->
            if (asmOp.asm_op_instr o).i_valid then None
            else
              Some
                (Stdlib.Option.value (unavailable_extra_op e)
                   ~default:"it is not valid for these sizes"));
      unavailable_slh_op;
      known_implicits = known_implicits;
      flagnames = List.map fst known_implicits;
    }

  let is_ct_sopn ?(doit = false) (o : extended_op) =
   if doit then (Sopn.asm_op_instr asmOp o).Sopn.i_doit = Sopn.DOIT
   else
     match o with
     | BaseOp (_, o) -> is_ct_asm_op o
     | ExtOp o -> is_ct_asm_extra o

  let internal_call_conv =
    { icall_reg   = List.map var_of_reg  internal_call_conv.icall_reg
    ; icall_regx  = List.map var_of_regx internal_call_conv.icall_regx
    ; icall_xreg  = List.map var_of_xreg internal_call_conv.icall_xreg
    ; icall_rflag = List.map var_of_flag internal_call_conv.icall_rflag
    }
end
