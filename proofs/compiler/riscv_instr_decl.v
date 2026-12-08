(* RISC-V 32I instruction set *)

From elpi.apps Require Import derive.std.
From mathcomp Require Import ssreflect ssrfun ssrbool seq eqtype ssralg ssrnat.
From mathcomp Require Import word_ssrZ.

Require Import
  sem_type
  shift_kind
  strings
  utils
  word.
Require xseq waes.
Require Import
  sopn
  sopn_semi
  arch_decl
  arch_utils.
Require Import riscv_decl.


Module E.
  Definition no_semantics : error := ErrType.
End E.

(* -------------------------------------------------------------------- *)
(* Printing. *)

Definition pp_name name args :=
  {|
    pp_aop_name := name;
    pp_aop_ext := PP_name;
    pp_aop_args := map (PPa_full reg_size) args;
  |}.

(* RISC-V declares encodings :
  - R type: reg reg -> reg (e.g.: ADD)
  - I type: reg imm -> reg (e.g.: ADDI)
  - S type: reg addr (reg + imm) (e.g.: STORE)
  - B type: reg reg imm (e.g.: BEQ), where imm captures the branch offset), equivalent to S type with imm * 2 (imm[12:1] instead of imm[11:0])
  - U type: imm -> reg (e.g.: LUI)
  - J type: imm -> reg (e.g.: JAL, update PC)
  *)

(* -------------------------------------------------------------------- *)
(* Data operand independent timing (field [id_doit]).

   Unlike x86 (Intel DOIT mode) and ARM (DIT bit), RISC-V has no
   execution mode guaranteeing data operand independent timing.  The
   reference is instead the ratified Zkt extension, "Data-Independent
   Execution Latency Subset" (chapter Zkt of the RISC-V Cryptography
   Extensions Volume I: Scalar & Entropy Source Instructions, also a
   chapter of the unprivileged ISA manual;
   https://github.com/riscv/riscv-crypto).  On a machine implementing
   Zkt, the instructions of its safe list "do not leak information about
   processed secret data through differences in execution latency".

   We set [id_doit := DOIT] exactly for the instructions of the Zkt safe
   list, restricted to the RV32IM subset modelled here:
   - RVI: lui, auipc, addi, slti, sltiu, xori, ori, andi, slli, srli,
     srai, add, sub, sll, slt, sltu, xor, srl, sra, or, and;
   - RVM: mul, mulh, mulhu, mulhsu.
   Division and remainder (div, divu, rem, remu) are deliberately
   excluded from Zkt — the spec notes that "cryptographers typically
   assume division to be variable-time" — hence [NOT_DOIT].  For the
   same reason they are not constant-time either, see [is_ct_asm_op] in
   compiler/src/riscv_arch_full.ml.

   Assembler pseudo-instructions are classified according to their
   canonical expansions, which only use Zkt-listed instructions:
   MV -> addi, NOT -> xori, NEG -> sub, LI -> lui+addi,
   LA -> auipc+addi.  (An assembler may substitute compressed forms;
   those are either themselves Zkt-listed — c.mv, c.addi, c.lui, ... —
   or, like c.li, only take immediate operands, i.e. program constants,
   so they cannot leak secret data either way.)

   Loads and stores are not in the Zkt list: their latency depends on
   the address (state of the memory hierarchy).  Jasmin's leakage model
   already leaks the address of every memory access, so checked programs
   never index memory with secret data.  As on the other architectures
   (Intel's DOIT list contains MOV, ARM's DIT covers LDR/STR), we
   moreover assume that the latency of a memory access does not depend
   on the transferred *values*, and mark LOAD and STORE as [DOIT].

   Two caveats, both documented in the Zkt chapter:
   - The latency requirement does not apply to HINT encodings of the
     listed instructions (typically rd = x0).  Jasmin never emits such
     encodings: x0 is not part of the declared register file
     (cf. riscv_decl.v), so it is never the destination of an
     instruction.
   - Zkt only constrains machines that implement it; on other machines
     no instruction carries any timing guarantee, and checking a program
     under the DOIT policy is only meaningful for Zkt hardware. *)

Definition RTypeInstruction_ext valid ws semi jazz_name asm_name (doit : doit_t) : instr_desc_t :=
  let tin := [:: lreg; lword ws ] in
  {|
      id_valid := valid;
      id_doit := doit;
      id_msb_flag := MSB_MERGE;
      id_tin := tin;
      id_in := [:: Ea 1; Ea 2 ];
      id_tout := [:: lreg];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 3;
      id_args_kinds := ak_reg_reg_reg;
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_s jazz_name; (* how to print it in Jasmin *)
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name asm_name; (* how to print it in asm *)
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
  |}.

Definition RTypeInstruction := RTypeInstruction_ext true.

Definition ITypeInstruction chk_imm ws semi jazz_name asm_name (doit : doit_t) : instr_desc_t :=
  let tin := [:: lreg; lword ws ] in
  {|
      id_valid := true;
      id_doit := doit;
      id_msb_flag := MSB_MERGE;
      (* imm are coded on 12 bits, not 32 *)
      id_tin := tin;
      id_in := [:: Ea 1; Ea 2 ];
      id_tout := [:: lreg];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 3;
      id_args_kinds :=  [:: [:: [:: CAreg]; [:: CAreg]; [:: CAimm (Some chk_imm) reg_size]]];
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_s jazz_name; (* how to print it in Jasmin *)
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name asm_name; (* how to print it in asm *)
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition ITypeInstruction_12s := ITypeInstruction CAimmC_riscv_12bits_signed.
Definition ITypeInstruction_5u  := ITypeInstruction CAimmC_riscv_5bits_unsigned.

(* -------------------------------------------------------------------- *)
(* RISC-V 32I Base Integer instructions (operators). *)

#[only(eqbOK)] derive
Variant riscv_op : Type :=
(* Arithmetic *)
| ADD                            (* Add register without carry *)
| ADDI                           (* Add immediate without carry *)
| SUB                            (* Sub without carry *)

(* Set less *)
| SLT                            (* Set less than *)
| SLTI                           (* Set less than immediate *)
| SLTU                           (* Set less than unsigned *)
| SLTIU                          (* Set less than immediate unsigned *)

(* Logical *)
| AND                            (* Bitwise AND with register *)
| ANDI                           (* Bitwise AND with immedate *)
| OR                             (* Bitwise OR with register *)
| ORI                            (* Bitwise OR with immediate *)
| XOR                            (* Bitwise XOR with register *)
| XORI                           (* Bitwise XOR with immediate *)

(* Shift *)
| SLL                            (* Shift Left Logical (by the 5 least significant bits of the second operand) *)
| SLLI                           (* Shift Left Logical with immediate (of 5 bits) *)
| SRL                            (* Shift Right Logical (by the 5 least significant bits of the second operand) *)
| SRLI                           (* Shift Right Logical with immediate (of 5 bits) *)
| SRA                            (* Shift Right Arithmetic (by the 5 least significant bits of the second operand) *)
| SRAI                           (* Shift Right Arithmetic with immediate (of 5 bits) *)

(* Pseudo instruction : Other data processing instructions *)
| MV                             (* Copy operand to destination *)
| LA                             (* Load address *)
| LI                             (* Load immediate up to 32 bits *)

(* Pseudo instruction : Negations *)
| NOT                            (* 1's complement *)
| NEG                            (* 2's complement *)

(* Loads *)
| LOAD of signedness & wsize     (* Load 8 / 16 or 32-bit & signed / unsigned *)

(* Stores *)
| STORE of wsize                 (* Store 8 / 16 or 32-bit values from the low bits of register to memory *)

(* RISC-V 32M Multiply instructions (operators). *)
| MUL                            (* Multiply two registers and write the least significant 32 bits of the result *)
| MULH                           (* Multiply two signed registers and write the most significant 32 bits of the result *)
| MULHU                          (* Multiply two unsigned registers and write the most significant 32 bits of the result *)
| MULHSU                         (* Multiply a signed and an unsigned registers and write the most significant 32 bits of the result *)

(* RISC-V 32M div and rem instructions *)
| DIV                            (* Divides two signed registers *)
| DIVU                           (* Divides two unsigned registers *)
| REM                            (* Remainder for two signed registers *)
| REMU                           (* Remainder for two unsigned registers *)

(* AES instructions *)
| AES32DSI
| AES32DSMI
| AES32ESI
| AES32ESMI
.

#[ export ]
Instance eqTC_riscv_op : eqTypeC riscv_op :=
  { ceqP := riscv_op_eqb_OK }.

Canonical riscv_op_eqType := @ceqT_eqType _ eqTC_riscv_op.


(* -------------------------------------------------------------------- *)
(* Common semantic types. *)

Notation ty_r := (sem_ltuple [:: lreg ]) (only parsing).
Notation ty_rr := (sem_ltuple [:: lreg; lreg ]) (only parsing).

(* -------------------------------------------------------------------- *)
(* Instruction semantics and description. *)

(* TODO: is this comment true? *)
(* All descriptions have [id_msb_flag] as [MSB_MERGE], but since all
   instructions have a 32-bit output, this is irrelevant. *)

(* Arithmetic *)
Definition riscv_add_semi (wn wm : ty_r) : ty_r := (wn + wm)%w.

Definition riscv_ADD_instr : instr_desc_t := RTypeInstruction riscv_add_semi "ADD" "add" DOIT.
Definition prim_ADD := ("ADD"%string, primM ADD).

Definition riscv_ADDI_instr : instr_desc_t := ITypeInstruction_12s riscv_add_semi "ADDI" "addi" DOIT.
Definition prim_ADDI := ("ADDI"%string, primM ADDI).


Definition riscv_sub_semi (wn wm : ty_r) : ty_r := (wn - wm)%w.

Definition riscv_SUB_instr : instr_desc_t := RTypeInstruction riscv_sub_semi "SUB" "sub" DOIT.
Definition prim_SUB := ("SUB"%string, primM SUB).


(* Set less *)
Definition riscv_slt_semi (wn wm : ty_r) : ty_r := if (wlt Signed wn wm) then 1%w else 0%w.

Definition riscv_SLT_instr : instr_desc_t := RTypeInstruction riscv_slt_semi "SLT" "slt" DOIT.
Definition prim_SLT := ("SLT"%string, primM SLT).

Definition riscv_SLTI_instr : instr_desc_t := ITypeInstruction_12s riscv_slt_semi "SLTI" "slti" DOIT.
Definition prim_SLTI := ("SLTI"%string, primM SLTI).


Definition riscv_sltu_semi (wn wm : ty_r) : ty_r := if (wlt Unsigned wn wm) then 1%w else 0%w.

Definition riscv_SLTU_instr : instr_desc_t := RTypeInstruction riscv_sltu_semi "SLTU" "sltu" DOIT.
Definition prim_SLTU := ("SLTU"%string, primM SLTU).

Definition riscv_SLTIU_instr : instr_desc_t := ITypeInstruction_12s riscv_sltu_semi "SLTIU" "sltiu" DOIT.
Definition prim_SLTIU := ("SLTIU"%string, primM SLTIU).


(* Logical *)
Definition riscv_and_semi (wn wm : ty_r) : ty_r := wand wn wm.

Definition riscv_AND_instr : instr_desc_t := RTypeInstruction riscv_and_semi "AND" "and" DOIT.
Definition prim_AND := ("AND"%string, primM AND).

Definition riscv_ANDI_instr : instr_desc_t := ITypeInstruction_12s riscv_and_semi "ANDI" "andi" DOIT.
Definition prim_ANDI := ("ANDI"%string, primM ANDI).


Definition riscv_or_semi (wn wm : ty_r) : ty_r := wor wn wm.

Definition riscv_OR_instr : instr_desc_t := RTypeInstruction riscv_or_semi "OR" "or" DOIT.
Definition prim_OR := ("OR"%string, primM OR).

Definition riscv_ORI_instr : instr_desc_t := ITypeInstruction_12s riscv_or_semi "ORI" "ori" DOIT.
Definition prim_ORI := ("ORI"%string, primM ORI).


Definition riscv_xor_semi (wn wm : ty_r): ty_r := wxor wn wm.

Definition riscv_XOR_instr : instr_desc_t := RTypeInstruction riscv_xor_semi "XOR" "xor" DOIT.
Definition prim_XOR := ("XOR"%string, primM XOR).

Definition riscv_XORI_instr : instr_desc_t := ITypeInstruction_12s riscv_xor_semi "XORI" "xori" DOIT.
Definition prim_XORI := ("XORI"%string, primM XORI).


(* Shift *)
Definition riscv_sll_semi (wn : ty_r) (wm : word U8) : ty_r := wshl wn (wunsigned (wand wm (wrepr U8 31))).

Definition riscv_SLL_instr : instr_desc_t := RTypeInstruction riscv_sll_semi "SLL" "sll" DOIT.
Definition prim_SLL := ("SLL"%string, primM SLL).

Definition riscv_SLLI_instr : instr_desc_t := ITypeInstruction_5u riscv_sll_semi "SLLI" "slli" DOIT.
Definition prim_SLLI := ("SLLI"%string, primM SLLI).


Definition riscv_srl_semi (wn : ty_r) (wm : word U8) : ty_r := wshr wn (wunsigned (wand wm (wrepr U8 31))).

Definition riscv_SRL_instr : instr_desc_t := RTypeInstruction riscv_srl_semi "SRL" "srl" DOIT.
Definition prim_SRL := ("SRL"%string, primM SRL).

Definition riscv_SRLI_instr : instr_desc_t := ITypeInstruction_5u riscv_srl_semi "SRLI" "srli" DOIT.
Definition prim_SRLI := ("SRLI"%string, primM SRLI).

Definition riscv_sra_semi (wn : ty_r) (wm : word U8) : ty_r := wsar wn (wunsigned (wand wm (wrepr U8 31))).

Definition riscv_SRA_instr : instr_desc_t := RTypeInstruction riscv_sra_semi "SRA" "sra" DOIT.
Definition prim_SRA := ("SRA"%string, primM SRA).

Definition riscv_SRAI_instr : instr_desc_t := ITypeInstruction_5u riscv_sra_semi "SRAI" "srai" DOIT.
Definition prim_SRAI := ("SRAI"%string, primM SRAI).


(* Pseudo instruction : Other data processing instructions *)
Definition riscv_MV_semi (wn : ty_r) : ty_r :=
  wn.

Definition riscv_MV_instr : instr_desc_t :=
  let tin := [:: lreg ] in
  let semi := riscv_MV_semi in
    {|
      id_valid := true;
      id_doit := DOIT; (* Expands to addi (Zkt-listed) *)
      id_msb_flag := MSB_MERGE;
      id_tin := tin;
      id_in := [:: Ea 1 ];
      id_tout := [:: lreg ];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 2;
      id_args_kinds := ak_reg_reg;
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_s "MV";
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name "mv";
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition prim_MV := ("MV"%string, primM MV).


Definition riscv_LA_semi (wn : ty_r) : ty_r :=
  wn.

(* The operand of LA: a global ([CAmemC_riscv_la]). *)
Definition ak_reg_addr_la :=
  [:: [:: [:: CAreg ]; [:: CAmem CAmemC_riscv_la ] ] ].

Definition riscv_LA_instr : instr_desc_t :=
  let tin := [:: lreg ] in
  let semi := riscv_LA_semi in
    {|
      id_valid := true;
      id_doit := DOIT; (* Expands to auipc + addi (Zkt-listed) *)
      id_msb_flag := MSB_MERGE;
      id_tin := [:: lreg ];
      id_in := [:: Ec 1 ];
      id_tout := [:: lreg ];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 2;
      id_args_kinds := ak_reg_addr_la;
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_s "LA";
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name "la";
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition prim_LA := ("LA"%string, primM LA).


Definition riscv_LI_semi (wn : ty_r) : ty_r :=
  wn.

Definition riscv_LI_instr : instr_desc_t :=
  let tin := [:: lreg ] in
  let semi := riscv_LI_semi in
    {|
      id_valid := true;
      id_doit := DOIT; (* Expands to lui + addi (Zkt-listed) *)
      id_msb_flag := MSB_MERGE;
      id_tin := tin;
      id_in := [:: Ea 1 ];
      id_tout := [:: lreg ];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 2;
      id_args_kinds := ak_reg_imm; (* this instruction accepts 32 bits immediate word *)
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_s "LI";
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name "li";
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition prim_LI := ("LI"%string, primM LI).


(* Pseudo instruction : Negations *)
Definition riscv_NOT_semi (wn : ty_r) : ty_r :=
  wnot wn.

Definition riscv_NOT_instr : instr_desc_t :=
  let tin := [:: lreg ] in
  let semi := riscv_NOT_semi in
    {|
      id_valid := true;
      id_doit := DOIT; (* Expands to xori (Zkt-listed) *)
      id_msb_flag := MSB_MERGE;
      id_tin := tin;
      id_in := [:: Ea 1 ];
      id_tout := [:: lreg ];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 2;
      id_args_kinds := ak_reg_reg;
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_s "NOT";
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name "not";
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition prim_NOT := ("NOT"%string, primM NOT).


Definition riscv_NEG_semi (wn : ty_r) : ty_r :=
  (- wn)%w.

Definition riscv_NEG_instr : instr_desc_t :=
  let tin := [:: lreg ] in
  let semi := riscv_NEG_semi in
    {|
      id_valid := true;
      id_doit := DOIT; (* Expands to sub (Zkt-listed) *)
      id_msb_flag := MSB_MERGE;
      id_tin := tin;
      id_in := [:: Ea 1 ];
      id_tout := [:: lreg ];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 2;
      id_args_kinds := ak_reg_reg;
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_s "NEG";
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name "neg";
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition prim_NEG := ("NEG"%string, primM NEG).


(* Loads *)
Definition string_of_sign s : string :=
  match s with
  | Signed => ""
  | Unsigned => "u"
  end.

Definition string_of_size ws : string :=
  match ws with
  | U8 => "b"
  | U16 => "h"
  | U32 => "w"
  | _ => "" (* does not apply *)
  end.

Definition pp_sign_sz (s: string) (sign:signedness) (sz : wsize) (_: unit) : string :=
  s ++ "_" ++ (if sign is Signed then "s" else "u")%string ++ string_of_wsize sz.

Definition riscv_extend_semi s ws' ws (w : word ws) : word ws' :=
  let extend := if s is Signed then sign_extend else zero_extend in
  extend ws' ws w.
Arguments riscv_extend_semi s ws' ws w /.

(* TODO: unaligned access are ok but very discouraged on RISC-V, should we allow them? *)
(* The memory argument of a load or store: its address is restricted to
   the encodable forms ([CAmemC_riscv_ldst] in riscv_decl.v). *)
Definition ak_reg_addr_ldst :=
  [:: [:: [:: CAreg ]; [:: CAmem CAmemC_riscv_ldst ] ] ].

Definition riscv_LOAD_instr s ws : instr_desc_t :=
  let tin := [:: lword ws ] in
  let semi := @riscv_extend_semi s reg_size ws in
    {|
      id_valid := if s is Signed then (ws <= U32)%CMP else (ws <= U16)%CMP ;
      id_doit := DOIT; (* Assumed, not in Zkt: see the note above *)
      id_msb_flag := MSB_MERGE;
      id_tin := tin;
      id_in := [:: Eu 1 ];
      id_tout := [:: lreg ];
      id_out := [:: Ea 0 ];
      id_semi_total := semi;
      id_nargs := 2;
      id_args_kinds := ak_reg_addr_ldst;
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_sign_sz "LOAD" s ws;
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name ("l" ++ string_of_size ws ++ string_of_sign s);
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition primS (f: signedness -> wsize -> riscv_op) :=
  PrimX86
    ([seq PVs Signed ws | ws <- [:: U8; U16; U32]] ++
      [seq PVs Unsigned ws | ws <- [:: U8; U16]])
    (fun s => if s is PVs sg ws then (Some (f sg ws)) else None).

Definition prim_LOAD := ("LOAD"%string, primS LOAD).


(* Stores *)
Definition riscv_STORE_instr ws : instr_desc_t :=
  let tin := [:: lword ws ] in
  let semi := @riscv_extend_semi Unsigned ws ws in
    {|
      id_valid := (ws <= U32)%CMP;
      id_doit := DOIT; (* Assumed, not in Zkt: see the note above *)
      id_msb_flag := MSB_MERGE; (* ? *)
      id_tin := [:: lword ws ];
      id_in := [:: Ea 0 ];
      id_tout := [:: lword ws ];
      id_out := [:: Eu 1 ];
      id_semi_total := semi;
      id_nargs := 2;
      id_args_kinds := ak_reg_addr_ldst;
      id_eq_size := refl_equal;
      id_check_dest := refl_equal;
      id_str_jas := pp_sz "STORE" ws;
      id_safe := [::];
      id_err := ErrSemUndef;
      id_init := [:: IBool true ];
      id_pp_asm := pp_name ("s" ++ string_of_size ws);
      id_wf := refl_equal;
      id_init_dflt := init_dflt_true erefl erefl;
      id_init_expr := erefl;
    |}.

Definition prim_STORE := ("STORE"%string, primP STORE).


(* A “multiplication instruction” is a special case of R-Type instruction that is only valid when the M extension is enabled. *)
Definition MulTypeInstruction := RTypeInstruction_ext riscv32_core_has_M.

(* RISC-V 32M Multiply instructions (operators). *)
Definition riscv_mul_semi (wn wm: ty_r) : ty_r := (wn * wm)%w.
Definition riscv_MUL_instr : instr_desc_t := MulTypeInstruction riscv_mul_semi "MUL" "mul" DOIT.
Definition prim_MUL := ("MUL"%string, primM MUL).

Definition riscv_mulh_semi (wn wm: ty_r) : ty_r := wmulhs wn wm.
Definition riscv_MULH_instr : instr_desc_t := MulTypeInstruction riscv_mulh_semi "MULH" "mulh" DOIT.
Definition prim_MULH := ("MULH"%string, primM MULH).

Definition riscv_mulhu_semi (wn wm: ty_r) : ty_r := wmulhu wn wm.
Definition riscv_MULHU_instr : instr_desc_t := MulTypeInstruction riscv_mulhu_semi "MULHU" "mulhu" DOIT.
Definition prim_MULHU := ("MULHU"%string, primM MULHU).

Definition riscv_mulhsu_semi (wn wm: ty_r) : ty_r := wmulhsu wn wm.
Definition riscv_MULHSU_instr : instr_desc_t := MulTypeInstruction riscv_mulhsu_semi "MULHSU" "mulhsu" DOIT.
Definition prim_MULHSU := ("MULHSU"%string, primM MULHSU).


(* RISC-V 32M div and rem instructions *)

(* Division by zero is specified, it must return all bits set *)
Definition riscv_div_semi (wn wm: ty_r) : ty_r :=
  if wm == 0%w then (-1%w)%w else wdivi wn wm.
Definition riscv_DIV_instr : instr_desc_t := MulTypeInstruction riscv_div_semi "DIV" "div" NOT_DOIT. (* Not in Zkt *)
Definition prim_DIV := ("DIV"%string, primM DIV).

(* Division by zero is specified, it must return all bits set *)
Definition riscv_divu_semi (wn wm: ty_r) : ty_r :=
  if wm == 0%w then (-1%w)%w else wdiv wn wm.
Definition riscv_DIVU_instr : instr_desc_t := MulTypeInstruction riscv_divu_semi "DIVU" "divu" NOT_DOIT. (* Not in Zkt *)
Definition prim_DIVU := ("DIVU"%string, primM DIVU).

Definition riscv_rem_semi (wn wm: ty_r) : ty_r := wmodi wn wm.
Definition riscv_REM_instr : instr_desc_t := MulTypeInstruction riscv_rem_semi "REM" "rem" NOT_DOIT. (* Not in Zkt *)
Definition prim_REM := ("REM"%string, primM REM).

Definition riscv_remu_semi (wn wm: ty_r) : ty_r := wmod wn wm.
Definition riscv_REMU_instr : instr_desc_t := MulTypeInstruction riscv_remu_semi "REMU" "remu" NOT_DOIT. (* Not in Zkt *)
Definition prim_REMU := ("REMU"%string, primM REMU).

(* Cryptography Extensions: Scalar Instructions *)

(* AES instructions *)
Definition Zkn_AES_instruction valid semi jazz_name asm_name : instr_desc_t :=
  {|
    id_valid := valid;
    id_doit := DOIT;
    id_msb_flag := MSB_MERGE;
    id_tin := [:: lreg; lreg; lword U8 ];
    id_in := [:: Ea 1; Ea 2; Ea 3 ];
    id_tout := [:: lreg ];
    id_out := [:: Ea 0 ];
    id_semi_total := semi;
    id_nargs := 4;
    id_args_kinds := [:: [:: [:: CAreg ]; [:: CAreg ]; [:: CAreg ]; [:: CAimm (Some CAimmC_riscv_2bits_unsigned) U8 ]]];
    id_eq_size := refl_equal;
    id_check_dest := refl_equal;
    id_str_jas := pp_s jazz_name;
    id_safe := [::];
    id_err := ErrSemUndef;
    id_init := [:: IBool true ];
    id_pp_asm := pp_name asm_name;
    id_wf := refl_equal;
    id_init_dflt := init_dflt_true erefl erefl;
    id_init_expr := erefl;
  |}.

(* AES Decryption *)
Definition aes32_semi (fwd: bool) (mix: bool) (w1 w2: wreg) (bs: u8) : wreg :=
  let j := Z.to_nat (wunsigned bs) in
  let si := split_vec VE8 w2 in
  let so := mapi (fun i w => if i == j then (if fwd then waes.Sbox else waes.InvSbox) w else 0%w) si in
  let soe := make_vec reg_size so in
  let mixed := (if mix then if fwd then waes.mix_column_fwd else waes.mix_column_inv else id) soe in
  wxor w1 mixed.

Definition aes32dsi_semi (w1 w2: wreg) (bs: u8) : wreg := aes32_semi false false w1 w2 bs.
Definition aes32dsmi_semi (w1 w2: wreg) (bs: u8) : wreg := aes32_semi false true w1 w2 bs.

Definition riscv_AES32DSI_instr := Zkn_AES_instruction riscv32_core_has_Zknd aes32dsi_semi "AES32DSI" "aes32dsi".
Definition prim_AES32DSI := ("AES32DSI"%string, primM AES32DSI).

Definition riscv_AES32DSMI_instr := Zkn_AES_instruction riscv32_core_has_Zknd aes32dsmi_semi "AES32DSMI" "aes32dsmi".
Definition prim_AES32DSMI := ("AES32DSMI"%string, primM AES32DSMI).

(* AES Encryption *)
Definition aes32esi_semi (w1 w2: wreg) (bs: u8) : wreg := aes32_semi true false w1 w2 bs.
Definition aes32esmi_semi (w1 w2: wreg) (bs: u8) : wreg := aes32_semi true true w1 w2 bs.

Definition riscv_AES32ESI_instr := Zkn_AES_instruction riscv32_core_has_Zkne aes32esi_semi "AES32ESI" "aes32esi".
Definition prim_AES32ESI := ("AES32ESI"%string, primM AES32ESI).

Definition riscv_AES32ESMI_instr := Zkn_AES_instruction riscv32_core_has_Zkne aes32esmi_semi "AES32ESMI" "aes32esmi".
Definition prim_AES32ESMI := ("AES32ESMI"%string, primM AES32ESMI).

(* -------------------------------------------------------------------- *)
(* Description of instructions. *)

Definition riscv_instr_desc (mn : riscv_op) : instr_desc_t :=
  match mn with
  | ADD => riscv_ADD_instr
  | ADDI => riscv_ADDI_instr
  | SUB => riscv_SUB_instr
  | SLT => riscv_SLT_instr
  | SLTI => riscv_SLTI_instr
  | SLTU => riscv_SLTU_instr
  | SLTIU => riscv_SLTIU_instr
  | AND => riscv_AND_instr
  | ANDI => riscv_ANDI_instr
  | OR => riscv_OR_instr
  | ORI => riscv_ORI_instr
  | XOR => riscv_XOR_instr
  | XORI => riscv_XORI_instr
  | SLL => riscv_SLL_instr
  | SLLI => riscv_SLLI_instr
  | SRL => riscv_SRL_instr
  | SRLI => riscv_SRLI_instr
  | SRA => riscv_SRA_instr
  | SRAI => riscv_SRAI_instr
  | MV => riscv_MV_instr
  | LA => riscv_LA_instr
  | LI => riscv_LI_instr
  | NOT => riscv_NOT_instr
  | NEG => riscv_NEG_instr
  | LOAD s ws => riscv_LOAD_instr s ws
  | STORE ws => riscv_STORE_instr ws
  | MUL => riscv_MUL_instr
  | MULH => riscv_MULH_instr
  | MULHU => riscv_MULHU_instr
  | MULHSU => riscv_MULHSU_instr
  | DIV => riscv_DIV_instr
  | DIVU => riscv_DIVU_instr
  | REM => riscv_REM_instr
  | REMU => riscv_REMU_instr
  | AES32DSI => riscv_AES32DSI_instr
  | AES32DSMI => riscv_AES32DSMI_instr
  | AES32ESI => riscv_AES32ESI_instr
  | AES32ESMI => riscv_AES32ESMI_instr
  end.

Definition riscv_prim_string : seq (string * prim_constructor riscv_op) := [::
  prim_ADD;
  prim_ADDI;
  prim_SUB;
  prim_SLT;
  prim_SLTI;
  prim_SLTU;
  prim_SLTIU;
  prim_AND;
  prim_ANDI;
  prim_OR;
  prim_ORI;
  prim_XOR;
  prim_XORI;
  prim_SLL;
  prim_SLLI;
  prim_SRL;
  prim_SRLI;
  prim_SRA;
  prim_SRAI;
  prim_MV;
  prim_LA;
  prim_LI;
  prim_NOT;
  prim_NEG;
  prim_LOAD;
  prim_STORE;
  prim_MUL;
  prim_MULH;
  prim_MULHU;
  prim_MULHSU;
  prim_DIV;
  prim_DIVU;
  prim_REM;
  prim_REMU;
  prim_AES32DSI;
  prim_AES32DSMI;
  prim_AES32ESI;
  prim_AES32ESMI
].

#[ export ]
Instance riscv_op_decl : asm_op_decl riscv_op :=
  {|
    instr_desc_op := riscv_instr_desc;
    prim_string := riscv_prim_string;
  |}.

Definition riscv_prog := @asm_prog _ _ _ _ _ _ _ riscv_op_decl.
