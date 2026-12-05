open Arch_decl
open X86_decl
open Wsize

module type X86_cpu = sig
  val cpu : X86_decl.x86_cpu
end

module type X86_input = sig
  include X86_cpu

 val call_conv : (register, register_ext, xmm_register, rflag, condt) calling_convention

end

let atoI decl =
  let open Prog in
  let mk_var k t s =
    V.mk s (Reg(k,Direct)) (Conv.ty_of_cty (Type.atype_of_ltype t)) L._dummy [] in

  match Arch_extra.MkAToIdent.mk decl mk_var with
  | Utils0.Error e ->
      let e = Conv.error_of_cerror (Printer.pp_err ~debug:true) e in
      raise (Utils.HiError e)
  | Utils0.Ok atoI -> atoI

module X86_core (C : X86_cpu) = struct
  type reg = register
  type regx = register_ext
  type xreg = xmm_register
  type nonrec rflag = rflag
  type cond = condt
  type asm_op = X86_instr_decl.x86_op
  type extra_op = X86_extra.x86_extra_op

  let atoI = atoI x86_decl
  let asm_e = X86_extra.x86_extra C.cpu atoI
  let aparams = X86_params.x86_params C.cpu atoI

  let not_saved_stack = (X86_params.x86_liparams C.cpu atoI).lip_not_saved_stack

  let pp_asm = Pp_x86.print_prog

  let callstyle = Arch_full.StackDirect

  (* A "call" to a symbol defined in the same object is resolved by the
     linker without any thunk on x86-64. *)
  let veneer_registers = []

  let sp_min_align = Wsize.U8

  (* One YMM store. *)
  let max_store_size = U256

  let known_implicits = ["OF","_of_"; "CF", "_cf_"; "SF", "_sf_"; "ZF", "_zf_"]

  let alloc_stack_need_extra _ = false

  let is_ct_asm_op (o : asm_op) =
    match o with
    | DIV _ | IDIV _ -> false
    | _ -> true

  (* All of the extra ops compile into CT instructions (no DIV). *)
  let is_ct_asm_extra (_o : extra_op) = true

  let pp_cpuid_flags fs =
    String.concat ", " (List.map X86_decl.x86_cpuid_flag_to_string fs)

  let unavailable_asm_op (o : asm_op) =
    match X86_instr_decl.x86_op_missing_cpuid C.cpu o with
    | [] -> None
    | fs -> Some ("it needs the CPUID flags " ^ pp_cpuid_flags fs)

  (* The instructions [o] is compiled to that the processor does not have,
     with the flags each of them needs. *)
  let unavailable_extra_op (o : extra_op) =
    let missing (i : asm_op) =
      match X86_instr_decl.x86_op_missing_cpuid C.cpu i with
      | [] -> None
      | fs ->
          let name = ((X86_instr_decl.x86_instr_desc_base i).id_pp_asm []).pp_aop_name in
          Some
            (Format.asprintf "%s, which needs the CPUID flags %s"
               (String.uppercase_ascii name) (pp_cpuid_flags fs))
    in
    match List.filter_map missing (X86_extra.x86_extra_op_instrs o) with
    | [] -> None
    | l -> Some ("it is compiled to " ^ String.concat "; " l)

  (* The protection of a vector is compiled to [Ox86SLHprotect]. *)
  let unavailable_slh_op (o : Slh_ops.slh_op) =
    match o with
    | SLHprotect ((U128 | U256) as ws) ->
        unavailable_extra_op (X86_extra.Ox86SLHprotect (Normal, ws))
    | _ -> None

end


module X86 (Lowering_params : X86_input) :
  Arch_full.Core_arch
    with type reg = register
     and type regx = register_ext
     and type xreg = xmm_register
     and type rflag = rflag
     and type cond = condt
     and type asm_op = X86_instr_decl.x86_op
     and type extra_op = X86_extra.x86_extra_op = struct

  include X86_core (Lowering_params)

  include Lowering_params

  let internal_call_conv = X86_decl.x86_internal_call_conv
end
