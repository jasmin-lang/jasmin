(* Assembly printer for ARMv8-A (AArch64).

   GNU assembler syntax, with Mach-O relocation operators when the target
   system is macOS (see [pp_ADR]). Each operand is printed as the
   instruction description requests it ([pp_arg]): a general-purpose
   register in its 32-bit W form or its 64-bit X form, by the size it is
   paired with; a SIMD&FP register as a vector with its arrangement, the
   number and size of its lanes ([v0.16b], [v0.4s], [v0.2s], [v0.1q],
   ...), as an element and the index of one of its lanes ([v1.s[2]]), as a
   list of vectors ([{ v1.16b }]), or through its scalar view of a given
   size ([q0], [s0], ...); a shift amount with the name of the shift
   ([lsl #3]), omitted when it is zero. Immediate values are printed as
   nonnegative integers. *)

open Arch_decl
open Utils
open PrintASM
open Asm_utils

(* Architecture imports*)
open Arm_common
open Armv8a_decl
open Armv8a_instr_decl

let arch = armv8a_decl

let imm_pre = "#"

(* We support the following AArch64 memory accesses.
   Offset addressing:
     - A base register and an immediate offset (displacement):
       [<reg>, #<imm>].
     - A base register and a register offset: [<reg>, <reg>].
     - A base register and a scaled register offset:
       [<reg>, <reg>, LSL #<imm>].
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

let pp_imm = pp_imm imm_pre

let pp_register = pp_register arch

(* The 32-bit (W) view of a general-purpose register. *)
let pp_wregister r =
  match pp_register r with
  | "xzr" -> "wzr"
  | "sp" -> "wsp"
  | s -> "w" ^ String.sub s 1 (String.length s - 1)

let pp_reg_address addr =
  let addr = parse_reg_address arch addr in
  pp_reg_address_aux addr.base addr.displacement addr.offset addr.scale

let pp_xreg = hash_to_string arch.toS_x.to_string

(* The element size specifier of lanes of [ve] bits ([b], [h], [s], [d],
   [q]). *)
let element_size (ve : Wsize.wsize) =
  match ve with
  | U8 -> "b"
  | U16 -> "h"
  | U32 -> "s"
  | U64 -> "d"
  | U128 -> "q"
  | U256 -> assert false

(* A SIMD&FP register [v<n>]: as a vector with the given arrangement
   ([v<n>.16b]), or through its scalar view of [scalar] bits ([b<n>],
   [h<n>], [s<n>], [d<n>], [q<n>]). *)
let pp_xregister ?arrangement ~scalar r =
  let v = pp_xreg r in
  match arrangement with
  | Some arr -> Format.asprintf "%s.%s" v arr
  | None -> element_size scalar ^ String.sub v 1 (String.length v - 1)

(* The arrangement of a vector of size [ws] with lanes of [ve] bits: the
   number of lanes and the element size ([8b], [16b], [4s], [1q], ...). *)
let vector_arrangement ve ws =
  let lanes = Prog.int_of_ws ws / Prog.int_of_ws ve in
  Format.asprintf "%d%s" lanes (element_size ve)

let pp_condt = hash_to_string string_of_condt

(* A64 has no conditional execution: a condition is always a proper operand
   (CSEL, CSET, ...), declared last in the argument list, so it is printed
   in place like any other operand. *)
let pp_asm_arg ?(wform = false) ?arrangement ?(scalar = Wsize.U128) (arg : (register, Arch_utils.empty, xregister, rflag, condt) asm_arg) =
  match arg with
  | Condt ct -> pp_condt ct
  | Imm (ws, w) -> pp_imm (Conv.z_unsigned_of_word ws w)
  | Reg r -> if wform then pp_wregister r else pp_register r
  | Regx _ -> .
  | Addr (Areg ra) -> pp_reg_address ra
  | Addr (Arip _) ->
      (* A global is read through its address, see [lower_glob_load]. *)
      hierror
        ~loc:Lnone
        ~kind:"assembly printing"
        ~internal:true
        "memory operand relative to the instruction pointer"
  | ImmRip _ -> assert false (* Only on the ARM M-profile. *)
  | XReg r -> pp_xregister ?arrangement ~scalar r

(* -------------------------------------------------------------------- *)

(* An operand, as the instruction description requests it. *)
let pp_arg (a : (register, Arch_utils.empty, xregister, rflag, condt) pp_arg) =
  match a with
  | PPa_full (ws, a) ->
      Some (pp_asm_arg ~wform:(Wsize.size_8_32 ws) ~scalar:ws a)
  | PPa_vec (ve, ws, a) ->
      Some (pp_asm_arg ~arrangement:(vector_arrangement ve ws) a)
  | PPa_lane (ve, r, Imm (ws, i)) ->
      Some
        (Format.asprintf "%s[%s]"
           (pp_asm_arg ~arrangement:(element_size ve) r)
           (Z.to_string (Conv.z_unsigned_of_word ws i)))
  | PPa_lane _ -> assert false
  | PPa_shift (sk, Imm (ws, n)) ->
      let n = Conv.z_unsigned_of_word ws n in
      if Z.equal n Z.zero then None
      else Some (Format.asprintf "%s %s" sk (pp_imm n))
  | PPa_shift _ -> assert false
  | PPa_list (ve, ws, rs) ->
      let arrangement = vector_arrangement ve ws in
      Some
        (Format.asprintf "{ %s }"
           (String.concat ", " (List.map (pp_asm_arg ~arrangement) rs)))

let pp_mnemonic op =
  let id = instr_desc Armv8a_decl.armv8a_decl Armv8a_instr_decl.armv8a_op_decl (None, op) in
  let pp = id.id_pp_asm [] in
  String.lowercase_ascii pp.pp_aop_name

(* Split an [ADR] instruction to a global symbol into an [ADRP]/[ADD]
   pair: [ADRP] computes the 4 KiB page of the address and [ADD] adds the
   offset within that page. ELF assemblers write these operands [sym] and
   [:lo12:sym]; Mach-O ones [sym@PAGE] and [sym@PAGEOFF]. *)
let pp_ADR dst p =
  let page, pageoff =
    if is_target_system_macos () then
      let pp_reloc r =
        Format.asprintf "%s@@%s+%a" global_datas_label r Z.pp_print (Conv.z_of_int32 p)
      in
      (pp_reloc "PAGE", pp_reloc "PAGEOFF")
    else
      let addr = pp_rip_address p in
      (addr, ":lo12:" ^ addr)
  in
  [ Instr ("adrp", [ dst; page ]);
    Instr ("add", [ dst; dst; pageoff ]) ]

module Armv8aTarget : AsmTargetBuilder.AsmTarget with
  type reg = Armv8a_decl.register
  and type regx = Arch_utils.empty
  and type xreg = Armv8a_decl.xregister
  and type rflag = Arm_common.rflag
  and type cond = Arm_common.condt
  and type asm_op = armv8a_asm_op
= struct

  type reg = Armv8a_decl.register
  type regx = Arch_utils.empty
  type xreg = Armv8a_decl.xregister
  type rflag = Arm_common.rflag
  type cond = Arm_common.condt
  type asm_op = armv8a_asm_op

  let headers = []

  let text_alignment = []

  let data_segment_header =
    [
      Instr (".p2align", ["5"]);
      Label global_datas_label
    ]

  (* A64 instructions must be 4-byte aligned. *)
  let function_directives = [ Instr (".p2align", ["2"]) ]

  (* The return address (X30) is saved on the stack around the body of
     export functions; SP must stay 16-byte aligned. *)
  let function_header =
    [
      Instr ("str", [ "x30"; "[sp, #-16]!" ])
    ]

  let function_tail =
    [
      Instr ("ldr", [ "x30"; "[sp], #16" ]);
      Instr ("ret", [])
    ]

  let pp_instr_r fn i =
    match i with
    | ALIGN ->
        (* A64 instructions are fixed-width: code is always 4-byte
           aligned, there is nothing to emit. *)
        []

    | LABEL (_, lbl) ->
        [ Label (string_of_label fn lbl) ]

    | STORELABEL (dst, lbl) ->
        [ Instr ("adr", [ pp_register dst; string_of_label fn lbl ]) ]

    | JMP lbl ->
        [ Instr ("b", [ pp_remote_label lbl ]) ]

    | JMPI arg ->
        begin match arg with
        | Reg R30 -> [ Instr ("ret", []) ]
        | Reg r -> [ Instr ("br", [ pp_register r ]) ]
        | _ ->
            hierror ~loc:Lnone ~kind:"assembly printing"
              "unsupported indirect jump argument"
        end

    | Jcc (lbl, ct) ->
        let iname = Format.asprintf "b.%s" (pp_condt ct) in
        [ Instr (iname, [ string_of_label fn lbl ]) ]

    | JAL (R30, lbl) ->
        [ Instr ("bl", [ pp_call_target lbl ]) ]

    | CALL _
    | JAL _ -> assert false

    | POPPC ->
        [ Instr ("ldr", [ "x30"; "[sp], #16" ]); Instr ("ret", []) ]

    | SysCall op ->
        [ Instr ("bl", [ pp_syscall op ]) ]

    | Declassify_val (lty, a) ->
        declassify_val (fun _lty a -> pp_asm_arg a) lty a

    | Declassify_mem (len, a) ->
        declassify_mem arch len a

    | AsmOp (op, args) ->
        let id = instr_desc Armv8a_decl.armv8a_decl Armv8a_instr_decl.armv8a_op_decl (None, op) in
        let pp = id.id_pp_asm args in
        match op, args with
        | ARMv8A_op (ADR, _), [ dst; Addr (Arip r) ] ->
            pp_ADR (pp_asm_arg dst) r
        | _, _ ->
            [ Instr (pp_mnemonic op, List.filter_map pp_arg pp.pp_aop_args) ]

end

module Armv8aBuilder = AsmTargetBuilder.Make(Armv8aTarget)

(* The directives that enable the architecture extensions required by the
   instructions of the program ([.arch_extension aes]), each once and in
   the order of their declaration, at the top of the file: the assembler
   then accepts these instructions without being told of the extensions on
   its command line. A program that requires none gets no directive. *)
let arch_extensions (prog : (_, _, _, _, _, armv8a_asm_op) asm_prog) =
  let extension (i : (_, _, _, _, _, armv8a_asm_op) asm_i) =
    match i.asmi_i with
    | AsmOp (ARMv8A_vop (vmn, _, _), _) -> armv8a_vmn_extension vmn
    | AsmOp (ARMv8A_op (mn, _), _) -> armv8a_mn_extension mn
    | _ -> None
  in
  List.concat_map (fun (_, fd) -> List.filter_map extension fd.asm_fd_body)
    prog.asm_funcs
  |> List.sort_uniq compare
  |> List.map (fun ext ->
         Header (".arch_extension", [ string_of_armv8a_extension ext ]))

let print_prog fmt prog =
  PrintASM.pp_asm fmt (arch_extensions prog @ Armv8aBuilder.asm_of_prog prog)
