open Arch_decl
open Arm_common
open Arm_decl


module type Arm_core_sig = sig
  val core : Arm_decl.arm_core
end

module type Arm_input = sig
  include Arm_core_sig
  val call_conv : (register, Arch_utils.empty, Arch_utils.empty, rflag, condt) calling_convention

end

module Arm_core (C : Arm_core_sig) = struct
  type reg = register
  type regx = Arch_utils.empty
  type xreg = Arch_utils.empty
  type nonrec rflag = rflag
  type cond = condt
  type asm_op = Arm_instr_decl.arm_op
  type extra_op = Arm_extra.arm_extra_op

  let atoI = X86_arch_full.atoI arm_decl

  let asm_e = Arm_extra.arm_extra C.core atoI
  let aparams = Arm_params.arm_params C.core atoI

  let known_implicits = ["NF", "_nf_"; "ZF", "_zf_"; "CF", "_cf_"; "VF", "_vf_"]

  let alloc_stack_need_extra sz =
    not (Arm_params_core.is_arith_small (Conv.cz_of_z sz))

  let is_ct_asm_op (o : asm_op) =
    match o with
    | ARM_op( (SDIV  | UDIV), _) -> false
    | _ -> true

  (* All of the extra ops compile into CT instructions (no DIV). *)
  let is_ct_asm_extra (_o : extra_op) = true

  let unavailable_asm_op _ = None

  let unavailable_extra_op _ = None

  let unavailable_slh_op _ = None

end

module Arm (Lowering_params : Arm_input) : Arch_full.Core_arch
  with type reg = register
   and type regx = Arch_utils.empty
   and type xreg = Arch_utils.empty
   and type rflag = rflag
   and type cond = condt
   and type asm_op = Arm_instr_decl.arm_op
   and type extra_op = Arm_extra.arm_extra_op = struct
  include Arm_core (Lowering_params)
  include Lowering_params

  (* TODO_ARM: r9 is a platform register. (cf. arch_decl)
     Here we assume it's just a variable register. *)

  let not_saved_stack =
    (Arm_params.arm_liparams core atoI).lip_not_saved_stack

  let pp_asm = Pp_arm_m4.print_prog core

  let callstyle = Arch_full.ByReg { call = Some LR; return = false }

  (* R12 is the AAPCS intra-procedure-call scratch register (ip), which is
     exactly what the long-branch veneers the linker synthesises use to hold
     the destination address. *)
  let veneer_registers = [ R12 ]

  (* Armv7-M guarantees that stack pointer values are at least 4-byte
     aligned: writes to SP force bits [1:0] to zero (Arm v7-M Architecture
     Reference Manual, B1.5.7), so a frame moving SP by a non-multiple of 4
     would be silently rounded by the hardware. *)
  let sp_min_align = Wsize.U32

  let max_store_size = Wsize.U32

  let internal_call_conv = Arm_decl.arm_internal_call_conv
end
