open Arch_decl
open PrintCommon
open Prog
open Utils
open PrintASM

let global_datas_label = "glob_data"

let pp_syscall (o : _ Syscall_t.syscall_t) =
  match o with
  | Syscall_t.RandomBytes _ -> "__jasmin_syscall_randombytes__"

(* Labels internal to a function must not appear in the symbol table of the
   object file. On ELF (and COFF) targets the assembler treats a symbol whose
   name starts with ".L" as such an assembler-local label; on Mach-O the
   convention is a bare "L" prefix. *)
let local_label_prefix () = if is_target_system_macos () then "L" else ".L"

let string_of_label name p =
  Format.asprintf "%s%s$%a" (local_label_prefix ()) (escape name) Z.pp_print (Conv.z_of_pos p)

let pp_remote_label (fn, lbl) =
  string_of_label fn.fn_name lbl

(* The target of a call on the ARM targets. A call only ever targets the
   entry point of a function that is not exported (the linearization pass
   refuses calls to exported ones, and a call targets the label heading the
   callee's body), and such a function is emitted under its bare name, which
   heads its body: the symbol and the label denote the same address.

   When the functions are laid out in sections of their own, the call is
   printed against the symbol: it then crosses a section boundary, so the
   assembler emits a relocation for it, and a relocation taken against an
   assembler-local label says nothing about the instruction set of its
   destination (ARM or Thumb), which the GNU linker refuses ("Unknown
   destination type"). The symbol is quoted: a bare symbol in operand
   position is misread by the assembler whenever it spells a register ("bl
   x0" on AArch64), whereas a quoted name is always a symbol (GNU as since
   binutils 2.26, and LLVM). Otherwise the assembler-local label is kept, as
   on x86-64 and RISC-V, whose calls never need a relocation of that kind. *)
let pp_call_target ((fn, lbl) : Label.remote_label) =
  if Glob_options.use_function_sections ()
  then Format.asprintf "\"%s\"" (escape fn.fn_name)
  else string_of_label fn.fn_name lbl

(* The ELF section holding the code of one function. The section type is
   spelled "%progbits" and not "@progbits" because "@" introduces a comment in
   the ARM flavour of the GNU assembler; "%progbits" is accepted by GNU as and
   by LLVM on every ELF target. *)
let text_section name =
  Header (".section", [ ".text." ^ name; "\"ax\""; "%progbits" ])

let mangle x =
  if is_target_system_macos () then
    Format.asprintf "_%s" x
  else x

let string_of_glob occurrences x =
  Hash.modify_def (-1) x.v_name Stdlib.Int.succ occurrences;
  let count =  Hash.find occurrences x.v_name in
  (* Adding the number of occurrences to the label to avoid names conflict *)
  let suffix = if count > 0 then Format.asprintf "$%d" count else "" in
  Format.asprintf "G$%s%s" (escape x.v_name) suffix

let format_glob_data globs names =
  (* Creating a Hashtable to count occurrences of a label name*)
  let occurrences = Hash.create 42 in
  let names =
    List.map (fun ((x, _), p) -> (Conv.var_of_cvar x, Conv.z_of_cz p)) names
  in
  let init = [], [] in
  let close (bytes, acc) = if bytes = [] then acc else Bytes (List.rev bytes) :: acc in
  let push b (bytes, acc) = (b :: bytes, acc) in
  let add_label x s = ([], Label x :: close s) in
  let finish s = s |> close |> List.rev in
  List.fold_lefti (fun s i b ->
      let b = Z.format "%3i" (Conv.z_unsigned_of_word U8 b) in
      match List.find (fun (_, p) -> Z.equal (Z.of_int i) p) names with
      | exception Not_found -> s |> push b
      | x, _ -> s |> add_label (string_of_glob occurrences x) |> push b
    ) init globs
  |> finish

(* TODO : Move*)
let hash_to_string (to_string : 'a -> string) =
  let tbl = Hashtbl.create 17 in
  fun r ->
    try Hashtbl.find tbl r
    with Not_found ->
      let s = to_string r in
      Hashtbl.add tbl r s;
      s

(* The operands of an instruction whose description prints each of them in
   the form of a size ([PPa_full]), paired with that size. *)
let pp_full_args (pp : _ pp_asm_op) =
  List.map
    (function
      | PPa_full (ws, a) -> (ws, a)
      | PPa_shift _ -> assert false)
    pp.pp_aop_args

let pp_imm imm_pre imm = Format.asprintf "%s%s" imm_pre (Z.to_string imm)

let pp_rip_address p : string =
  Format.asprintf "%s+%a" global_datas_label Z.pp_print (Conv.z_of_int32 p)

let pp_register arch = hash_to_string arch.toS_r.to_string

type parsed_reg_address = {
  base : string;
  displacement : string option;
  offset : string option;
  scale : string option;
}

let parse_reg_address_opt (arch : ('a, 'b, 'c, 'd, 'e) arch_decl) addr =
  let base = Option.map (pp_register arch) addr.ad_base in
  let displacement = Conv.z_of_word (arch_pd arch) addr.ad_disp in
  let displacement =
    if Z.equal displacement Z.zero then None
    else Some (Z.to_string displacement)
  in
  let offset = Option.map (pp_register arch) addr.ad_offset in
  let scale = Conv.z_of_nat addr.ad_scale in
  let scale =
    if Z.equal scale Z.zero then None else Some (Z.to_string scale)
  in
  (base, displacement, offset, scale)

let parse_reg_address (arch : ('a, 'b, 'c, 'd, 'e) arch_decl) addr =
  match parse_reg_address_opt arch addr with
  | None, _, _, _ ->
      (* The conditions on the memory arguments require a base register. *)
      hierror ~loc:Lnone ~kind:"assembly printing" ~internal:true
        "address without a base register"
  | Some base, displacement, offset, scale ->
      { base; displacement; offset; scale }

(* Any address is printed, including one that no instruction accepts. *)
let pp_reg_address (arch : ('a, 'b, 'c, 'd, 'e) arch_decl) addr =
  let base, displacement, offset, scale = parse_reg_address_opt arch addr in
  let offset =
    Option.map
      (fun o -> match scale with None -> o | Some s -> o ^ " << " ^ s)
      offset
  in
  match List.filter_map Fun.id [ base; displacement; offset ] with
  | [] -> "0"
  | terms -> String.concat " + " terms

let pp_address (arch : ('a, 'b, 'c, 'd, 'e) arch_decl) = function
 | Areg ra -> pp_reg_address arch ra
 | Arip r -> pp_rip_address r


let declassify_mem (arch : ('a, 'b, 'c, 'd, 'e) arch_decl) len a =
  let s = Format.sprintf "declassify_mem %s [%s]" (Z.to_string (Conv.z_of_cz len)) (pp_address arch a) in
  [Comment s]

(* The argument of a declassification is printed in a comment: a memory
   operand needs not be one that the instructions of the architecture accept. *)
let pp_declassify_arg (arch : ('a, 'b, 'c, 'd, 'e) arch_decl) pp_asm_arg _lty a =
  match a with
  | Addr a -> Format.sprintf "[%s]" (pp_address arch a)
  | _ -> pp_asm_arg a

let declassify_val pp_asm_arg_ty lty a =
    let sa = pp_asm_arg_ty lty a in
    let s = Format.sprintf "declassify_val %s %s" (PrintCommon.string_of_ltype lty) sa in
    [Comment s]

