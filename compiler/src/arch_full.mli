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

(* x86    : StackDirect 
   arm v7 : ByReg (Some ra)
   riscV  : ByReg (can it be StackDirect too ?)
*)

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

  (* Minimal alignment of every stack frame; see arch_full.ml. *)
  val sp_min_align : Wsize.wsize

  (* Widest store the architecture can perform in one instruction; see
     arch_full.ml. *)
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

module Arch_from_Core_arch (A : Core_arch) : Arch
       with type reg = A.reg
        and type regx =  A.regx
        and type xreg = A.xreg
        and type rflag = A.rflag
        and type cond = A.cond
        and type asm_op = A.asm_op
        and type extra_op = A.extra_op
