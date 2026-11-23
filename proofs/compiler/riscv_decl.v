From elpi.apps Require Import derive.std.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype fintype ssralg.
From mathcomp Require Import word_ssrZ.

Require Import
  expr
  flag_combination
  sem_type
  shift_kind
  strings
  utils
  wsize.

Require Import
  arch_decl
  arch_utils.

(* --------------------------------------------- *)
Definition riscv_reg_size := U32.
Definition riscv_xreg_size := U64. (* Unused *)

(* -------------------------------------------------------------------- *)
(* Registers. *)
(* According to the RISC-V ABI, X3/GP and X4/TP are unallocatable, so we do not
   model them. *)
#[only(eqbOK)] derive
Variant register : Type :=
| RA  | SP  | X5  | X6  | X7  | X8              (* General-purpose registers. *)
| X9  | X10 | X11 | X12 | X13 | X14 | X15 | X16 (* General-purpose registers. *)
| X17 | X18 | X19 | X20 | X21 | X22 | X23 | X24 (* General-purpose registers. *)
| X25 | X26 | X27 | X28 | X29 | X30 | X31.      (* General-purpose registers. *)

#[ export ]
Instance eqTC_register : eqTypeC register :=
  { ceqP := register_eqb_OK }.

Canonical riscv_register_eqType := @ceqT_eqType _ eqTC_register.

Definition registers :=
  [::  RA;  SP;  X5;  X6;  X7;  X8;
       X9; X10; X11; X12; X13; X14; X15; X16;
      X17; X18; X19; X20; X21; X22; X23; X24;
      X25; X26; X27; X28; X29; X30; X31
  ].


Lemma register_fin_axiom : Finite.axiom registers.
Proof. by case. Qed.

#[ export ]
Instance finTC_register : finTypeC register :=
  {
    cenum  := registers;
    cenumP := register_fin_axiom;
  }.

Canonical register_finType := @cfinT_finType _ finTC_register.

Definition register_to_string (r : register) : string :=
  match r with
  | RA  => "ra"
  | SP  => "sp"
  | X5  => "x5"
  | X6  => "x6"
  | X7  => "x7"
  | X8  => "x8"
  | X9  => "x9"
  | X10 => "x10"
  | X11 => "x11"
  | X12 => "x12"
  | X13 => "x13"
  | X14 => "x14"
  | X15 => "x15"
  | X16 => "x16"
  | X17 => "x17"
  | X18 => "x18"
  | X19 => "x19"
  | X20 => "x20"
  | X21 => "x21"
  | X22 => "x22"
  | X23 => "x23"
  | X24 => "x24"
  | X25 => "x25"
  | X26 => "x26"
  | X27 => "x27"
  | X28 => "x28"
  | X29 => "x29"
  | X30 => "x30"
  | X31 => "x31"
  end.

#[ export ]
Instance reg_toS : ToString (lword riscv_reg_size) register :=
  {| category  := "register"
   ; to_string := register_to_string
  |}.


(* -------------------------------------------------------------------- *)
(* Conditions. *)

#[only(eqbOK)] derive
Variant condition_kind :=
| EQ               (* Equal. *)
| NE               (* Not equal. *)
| LT of signedness (* Signed / Unsigned less than. *)
| GE of signedness (* Signed / Unsigned greater than or equal to. *)
.

#[only(eqbOK)] derive
Record condt := {
  cond_kind : condition_kind;
  cond_fst : option register;
  cond_snd : option register;
}.

#[ export ]
Instance eqTC_condt : eqTypeC condt :=
  { ceqP := condt_eqb_OK }.

Canonical condt_eqType := @ceqT_eqType _ eqTC_condt.

(* -------------------------------------------------------------------- *)
(* Dummy Flag combinations. *)

(* TODO: should we fail/return None instead of this dummy? *)
Definition riscv_fc_of_cfc (cfc : combine_flags_core) : flag_combination :=
  FCVar0 .

#[global]
Instance riscv_fcp : FlagCombinationParams :=
  {
    fc_of_cfc := riscv_fc_of_cfc;
  }.

(* -------------------------------------------------------------------- *)
(* Architecture declaration. *)

Notation register_ext := empty.
Notation xregister := empty.
Notation rflag := empty.

(* Immediate conditions for RISC-V. *)
#[only(eqbOK)] derive
Variant riscv_caimm_cond :=
  | CAimmC_riscv_12bits_signed
  | CAimmC_riscv_5bits_unsigned
  | CAimmC_riscv_2bits_unsigned.

#[ export ]
Instance eqTC_riscv_caimm_cond : eqTypeC riscv_caimm_cond :=
  { ceqP := riscv_caimm_cond_eqb_OK }.

Definition riscv_check_CAimm (checker : riscv_caimm_cond) ws (w : word ws) : bool :=
  match checker with
  | CAimmC_riscv_12bits_signed =>
     let i := wsigned w in
     (-2048 <=? i)%Z && (i <=? 2047)%Z
  | CAimmC_riscv_5bits_unsigned =>
     let i := wunsigned w in
     (i <=? 31)%Z
  | CAimmC_riscv_2bits_unsigned =>
     let i := wunsigned w in
     (i <=? 3)%Z
  end.

Definition riscv_caimm_cond_pp (checker : riscv_caimm_cond) : string :=
  match checker with
  | CAimmC_riscv_12bits_signed => "[-2048, 2047]"
  | CAimmC_riscv_5bits_unsigned => "[0, 31]"
  | CAimmC_riscv_2bits_unsigned => "[0, 3]"
  end%string.

(* Memory-argument conditions (see [camem_cond] in arch_decl.v).
   [CAmemC_riscv_ldst]: the address of a load or store, [<imm>(<rs1>)]: a
   base register and a signed 12-bit offset, with no offset register
   (RISC-V ISA, RV32I, "Load and Store Instructions"), or a global, through
   the pseudo-instruction [lw rd, symbol] that the assembler expands into
   [auipc] and the access.
   [CAmemC_riscv_la]: the operand of LA, [<symbol>]: a global, the
   pseudo-instruction having no register form. *)
#[only(eqbOK)] derive
Variant riscv_camem_cond :=
  | CAmemC_riscv_ldst
  | CAmemC_riscv_la.

#[ export ]
Instance eqTC_riscv_camem_cond : eqTypeC riscv_camem_cond :=
  { ceqP := riscv_camem_cond_eqb_OK }.

Definition is_ldst_reg_address (ra : reg_address_ register riscv_reg_size) : bool :=
  isSome ra.(ad_base) && ~~ isSome ra.(ad_offset)
  && let d := wsigned ra.(ad_disp) in ((-2048 <=? d) && (d <=? 2047))%Z.

Definition riscv_check_CAmem
  (checker : riscv_camem_cond) (a : address_ register riscv_reg_size) : bool :=
  match checker, a with
  | CAmemC_riscv_ldst, Arip _ => true
  | CAmemC_riscv_ldst, Areg ra => is_ldst_reg_address ra
  | CAmemC_riscv_la, Arip _ => true
  | CAmemC_riscv_la, Areg _ => false
  end.

Definition riscv_camem_cond_pp (checker : riscv_camem_cond) : seq string :=
  match checker with
  | CAmemC_riscv_ldst => [:: "[base + imm], imm in [-2048, 2047]" ]
  | CAmemC_riscv_la => [:: "a global" ]
  end%string.

#[ export ]
Instance riscv_decl : arch_decl register register_ext xregister rflag condt :=
  { reg_size  := riscv_reg_size
  ; xreg_size := riscv_xreg_size
  ; cond_eqC  := eqTC_condt
  ; toS_r     := reg_toS
  ; toS_rx    := empty_toS lword32
  ; toS_x     := empty_toS lword64
  ; toS_f     := empty_toS lbool
  ; reg_size_neq_xreg_size := refl_equal
  ; ad_rsp := SP
  ; ad_fcp := riscv_fcp
  ; caimm_cond := riscv_caimm_cond
  ; caimm_cond_eqC := eqTC_riscv_caimm_cond
  ; caimm_cond_pp := riscv_caimm_cond_pp
  ; check_CAimm := riscv_check_CAimm
  ; camem_cond := riscv_camem_cond
  ; camem_cond_eqC := eqTC_riscv_camem_cond
  ; camem_cond_pp := riscv_camem_cond_pp
  ; check_CAmem := riscv_check_CAmem
  }.

Definition riscv_linux_call_conv : calling_convention :=
let saved :=
  map ARReg [:: SP; X8; X9; X18; X19; X20; X21; X22; X23; X24; X25; X26; X27 ] in
{| callee_saved := saved
 ; callee_saved_not_bool := erefl true
 ; callee_saved_has_rsp  := erefl true
 ; syscall_preserved := saved
 ; syscall_preserved_subset := erefl true
 ; call_reg_args  := [:: X10; X11; X12; X13; X14; X15; X16; X17 ]
 ; call_xreg_args := [::]
 ; call_reg_ret   := [:: X10; X11]
 ; call_xreg_ret  := [::]
 ; call_reg_ret_uniq := erefl true;
|}.


Definition riscv_internal_call_conv : internal_calling_convention :=
  {| icall_reg   := [:: X10; X11; X12; X13; X14; X15; X16; X17; X5; X6; X7; X8; X9;
                             X18; X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; X31 ]
   ; icall_regx  := [::]
   ; icall_xreg  := [::]
   ; icall_rflag := [::]
  |}.

(** Available extensions *)
Class riscv32_core :=
  {
    riscv32_core_has_M: bool;
    riscv32_core_has_Zknd: bool;
    riscv32_core_has_Zkne: bool;
  }.

(* A default instance with all know extensions enabled. *)
#[global]
Instance riscv32_core_full : riscv32_core :=
  {
    riscv32_core_has_M := true;
    riscv32_core_has_Zknd := true;
    riscv32_core_has_Zkne := true;
  }.
