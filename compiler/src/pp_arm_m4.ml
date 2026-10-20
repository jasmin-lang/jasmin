(* Assembly printer for ARMv7-M (Cortex-M3 and Cortex-M4) and ARMv8.1-M.

We always use the Unified Assembly Language (UAL).
Each operand is printed as the instruction description requests it
([pp_arg]): a shift amount with the name of the shift ([lsl #3]).
Immediate values (denoted <imm>) are always nonnegative integers.
*)

open Arch_decl
open Utils
open PrintASM
open Asm_utils

(* Architecture imports*)
open Arm_common
open Arm_decl
open Arm_instr_decl
open Arm_expand_imm

let arch = arm_decl

let imm_pre = "#"

(* We support the following ARMv7-M memory accesses.
   Offset addressing:
     - A base register and an immediate offset (displacement):
       [<reg>, #+/-<imm>] (where + can be omitted).
     - A base register and a register offset: [<reg>, <reg>].
     - A base register and a scaled register offset: [<reg>, <reg>, LSL #<imm>].
*)
let pp_reg_address_aux base disp off scal =
  match (disp, off, scal) with
  | None, None, None ->
      Format.asprintf "[%s]" base
  | Some disp, None, None ->
      Format.asprintf "[%s, %s%s]" base imm_pre disp
  | None, Some off, None ->
      Format.asprintf "[%s, %s]" base off
  | None, Some off, Some scal ->
      Format.asprintf "[%s, %s, lsl %s%s]" base off imm_pre scal
  | _, _, _ ->
    hierror
      ~loc:Lnone
      ~kind:"assembly printing"
      ~internal:true
      "the address computation is too complex: an intermediate variable might be needed"

let pp_brace s = Format.asprintf "{%s}" s

let pp_imm = pp_imm imm_pre

let pp_register = pp_register arch

let pp_reg_address addr =
  let addr = parse_reg_address arch addr in
  pp_reg_address_aux addr.base addr.displacement addr.offset addr.scale

let pp_condt = hash_to_string string_of_condt

let pp_asm_arg (arg : (register, Arch_utils.empty, Arch_utils.empty, rflag, condt) asm_arg) =
  match arg with
  | Condt c -> Some (pp_condt c)
  | Imm (ws, w) -> Some (pp_imm (Conv.z_unsigned_of_word ws w))
  | Reg r -> Some (pp_register r)
  | Regx _ -> .
  | ImmRip (RipLo16, r) -> Some ("#:lower16:" ^ pp_rip_address r)
  | ImmRip (RipHi16, r) -> Some ("#:upper16:" ^ pp_rip_address r)
  | Addr (Areg ra) ->
      Some (pp_reg_address ra)
  | Addr (Arip _) ->
      (* A global is read through its address, see [lower_glob_load]. *)
      hierror
        ~loc:Lnone
        ~kind:"assembly printing"
        ~internal:true
        "memory operand relative to the instruction pointer"
  | XReg _ -> .

(* -------------------------------------------------------------------- *)

let pp_set_flags opts = if opts.set_flags then "s" else ""

(* The condition of a conditional instruction ([PP_ct]): a suffix of the
   mnemonic, and the [it] instruction before it. *)
let pp_conditional pp =
  match pp.pp_aop_ext with
  | PP_ct (Condt ct) -> pp_condt ct
  | _ -> ""

(* An operand, as the instruction description requests it. *)
let pp_arg (a : (register, Arch_utils.empty, Arch_utils.empty, rflag, condt) pp_arg) =
  match a with
  | PPa_full (_, a) -> pp_asm_arg a
  | PPa_shift (sk, a) -> Option.map (Format.asprintf "%s %s" sk) (pp_asm_arg a)
  | PPa_vec _ | PPa_list _ | PPa_lane _ -> assert false

let pp_mnemonic_ext op_decl (ARM_op (_, opts) as op) suff args =
  let id = instr_desc Arm_decl.arm_decl op_decl (None, op) in
  let pp = id.id_pp_asm args in
  Format.asprintf "%s%s%s%s" pp.pp_aop_name suff (pp_set_flags opts) (pp_conditional pp)

(* To conform to the Unified Assembly Language (UAL) of ARM, IT instructions
   must be introduced *in addition* to conditional suffixes. *)
let get_IT pp =
  match pp.pp_aop_ext with
  | PP_ct (Condt c) -> [ Instr ("it", [ pp_condt c ]) ]
  | _ -> []

module ArgChecker : sig
  (* Return the (possibly empty) suffix for the mnemonic according to its
     arguments.
     The immediates were checked in assembly generation
     ([CAimmC_arm_wencoding] in arm_decl.v): an unencodable one here is an
     internal error.
     The arguments are the operands printed in full ([PPa_full]): the shift
     amount of a shifted-register form ([PPa_shift]) takes no part in the
     check nor in the choice of the suffix. *)
  val check_args :
    arm_op ->
    (Wsize.wsize * (register, Arch_utils.empty, Arch_utils.empty, rflag, condt) asm_arg)
    list ->
    string
end = struct
  let exn_imm_too_big n =
    hierror
      ~loc:Lnone
      ~kind:"assembly printing"
      ~internal:true
      "invalid immediate (%s is too large)."
      (Z.to_string (Conv.z_of_cz n))

  let exn_imm_shifted n =
    hierror
      ~loc:Lnone
      ~kind:"assembly printing"
      ~internal:true
      "unsupported immediate (%s needs a shift with carry)."
      (Z.to_string (Conv.z_of_cz n))

  let chk_imm args n on_shift on_none =
    match List.at args n with
    | _, Imm (_, w) -> (
        let n = Word0.wunsigned Wsize.U32 w in
        match ei_kind n with
        | EI_shift -> on_shift n
        | EI_none -> on_none n
        | _ -> "")
    (* A half of a global address needs the 16-bit W-encoding. *)
    | _, ImmRip _ -> "w"
    | _ -> ""

  let chk_w12_encoding opts n =
    if opts.set_flags || not (is_w12_encoding n) then exn_imm_too_big n
    else "w"

  let chk_w16_encoding opts n =
    if opts.set_flags || not (is_w16_encoding n) then exn_imm_too_big n
    else "w"

  (* Accept [EI_shift], reject [EI_none]. *)
  let chk_imm_accept_shift args n = chk_imm args n (fun _ -> "") exn_imm_too_big

  (* Accept [EI_shift], force W-encoding of 12-bits on [EI_none]. *)
  let chk_imm_accept_shift_w12 args n opts =
    chk_imm args n (fun _ -> "") (chk_w12_encoding opts)

  (* Reject [EI_shift] and [EI_none]. *)
  let chk_imm_reject_shift args n =
    chk_imm args n exn_imm_shifted exn_imm_too_big

  (* We need to avoid encoding T2 when the constant is a shift to avoid setting
     the carry flag.
     We force the W-encoding of 16-bits on both [EI_shift] and [EI_none]. *)
  let chk_imm_w16_encoding args n opts =
    chk_imm args n (chk_w16_encoding opts) (chk_w16_encoding opts)

  let check_args (ARM_op (mn, opts)) args =
    match mn with
    | ADC | SBC | RSB -> chk_imm_accept_shift args 2
    | CMP | CMN -> chk_imm_accept_shift args 1
    | ADD | SUB -> chk_imm_accept_shift_w12 args 2 opts
    | MOV -> chk_imm_w16_encoding args 1 opts
    | AND | BIC | EOR | ORR -> chk_imm_reject_shift args 2
    | MVN | TST -> chk_imm_reject_shift args 1
    | MUL | MLA | MLS | SDIV | UDIV | UMULL | UMAAL | UMLAL | SMULL | SMLAL
    | SMMUL | SMMULR | SMUL_hw _ | SMLA_hw _ | SMULW_hw _ | BFC | BFI | ASR
    | LSL | LSR | ROR | REV | REV16 | REVSH | MOVT | UBFX | UXTB | UXTH
    | SBFX | SXTB | SXTH | CLZ | LDR | LDRB | LDRH | LDRSB | LDRSH | STR | STRB | STRH
    | CSEL | CSINC | CSINV | CSNEG
      -> ""
end

module ArmTarget (C : sig val core : arm_core end) :
AsmTargetBuilder.AsmTarget with
type reg = Arm_decl.register
and type regx = Arch_utils.empty
and type xreg = Arch_utils.empty
and type rflag = Arm_common.rflag
and type cond = Arm_common.condt
and type asm_op = arm_op
= struct

  (* The descriptors of the core, built once: [arm_op_decl] builds the
     table of the intrinsics. *)
  let op_decl = Arm_instr_decl.arm_op_decl C.core

  type reg = Arm_decl.register
  type regx = Arch_utils.empty
  type xreg = Arch_utils.empty
  type rflag = Arm_common.rflag
  type cond = Arm_common.condt
  type asm_op = arm_op

  let headers = [ Instr (".thumb", []); Instr (".syntax unified", []) ]

  let text_alignment = [ Header (".p2align", ["1"]) ]

  let data_segment_header =
    [
      Instr (".p2align", ["5"]) ;
      Label global_datas_label
    ]

  let function_tail =
    (* TODO_ARM: Review. *)
    [ Instr ("pop", [ "{pc}" ]) ]

  let function_directives =
    [
      Header (".thumb_func", [])
    ]

  let function_header =
    [
        Instr ("push", [pp_brace (pp_register LR)])
    ]

  let pp_instr_r fn i =
    match i with
    | ALIGN ->
        failwith "TODO_ARM: pp_instr align"

    | LABEL (_, lbl) ->
        [ Label (string_of_label fn lbl) ]

    | STORELABEL (dst, lbl) ->
        [ Instr ("adr", [ pp_register dst; string_of_label fn lbl ]) ]

    | JMP lbl ->
        [ Instr ("b", [ pp_remote_label lbl ]) ]

    | JMPI arg ->
        (* TODO_ARM: Review. *)
        let lbl =
          match arg with
          | Reg r -> pp_register r
          | _ -> failwith "TODO_ARM: pp_instr jmpi"
        in
        [ Instr ("bx", [ lbl ]) ]

    | Jcc (lbl, ct) ->
        let iname = Format.asprintf "b%s" (pp_condt ct) in
        [ Instr (iname, [ string_of_label fn lbl ]) ]

    | JAL (LR, lbl) ->
        [ Instr ("bl", [ pp_call_target lbl ]) ]

    | CALL _
    | JAL _ -> assert false

    | POPPC ->
        [ Instr ("pop", [ "{pc}" ]) ]

    | SysCall op ->
        [Instr ("bl", [ pp_syscall op ])]

    | Declassify_val (lty, a) ->
        let pp_arg _lty a =
          match a with
          | Addr (Arip r) -> pp_rip_address r
          | _ -> Option.default "" (pp_asm_arg a)
        in
        declassify_val pp_arg lty a

    | Declassify_mem (len, a) ->
        declassify_mem arch len a

    | AsmOp (op, args) ->
        let id = instr_desc arm_decl op_decl (None, op) in
        let pp = id.id_pp_asm args in
        (* We need to perform the check even if we don't use the suffix, for
           instance for [LDR] or [STR]. *)
        let full_args =
          List.filter_map
            (function PPa_full (ws, a) -> Some (ws, a) | PPa_shift _ -> None
                      | PPa_vec _ | PPa_list _ | PPa_lane _ -> assert false)
            pp.pp_aop_args
        in
        let suff = ArgChecker.check_args op full_args in
        let name = pp_mnemonic_ext op_decl op suff args in
        let args = List.filter_map pp_arg pp.pp_aop_args in
        get_IT pp @ [ Instr (name, args) ]


end

let print_prog core fmt prog =
  let module C = struct let core = core end in
  let module ArmBuilder = AsmTargetBuilder.Make (ArmTarget (C)) in
  PrintASM.pp_asm fmt (ArmBuilder.asm_of_prog prog)
