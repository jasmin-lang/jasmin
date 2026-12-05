From elpi.apps Require Import derive.std.
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype choice fintype.
From mathcomp Require Import word_ssrZ.
Require oseq.
From Coq Require Import ZArith Utf8 Relation_Operators.
Require Import
  utils
  strings wsize
  memory_model
  (* word *)
  global
  oseq
  sem_type.
Require Import flag_combination.
Require Import
  arch_decl
  arch_utils.

(* --------------------------------------------- *)
Definition x86_reg_size  := U64.
Definition x86_xreg_size := U256.

(* -------------------------------------------------------------------- *)
#[only(eqbOK)] derive
Variant register : Type :=
  | RAX | RCX | RDX | RBX | RSP | RBP | RSI | RDI
  | R8  | R9  | R10 | R11 | R12 | R13 | R14 | R15.

(* -------------------------------------------------------------------- *)
#[only(eqbOK)] derive
Variant register_ext : Type :=
  | MM0 | MM1 | MM2 | MM3 | MM4 | MM5 | MM6 | MM7.

(* -------------------------------------------------------------------- *)
#[only(eqbOK)] derive
Variant xmm_register : Type :=
  | XMM0 | XMM1 | XMM2 | XMM3
  | XMM4 | XMM5 | XMM6 | XMM7
  | XMM8 | XMM9 | XMM10 | XMM11
  | XMM12 | XMM13 | XMM14 | XMM15.

(* -------------------------------------------------------------------- *)
#[only(eqbOK)] derive
Variant rflag : Type :=
  | CF | PF | ZF | SF | OF.

(* -------------------------------------------------------------------- *)
#[only(eqbOK)] derive
Variant condt : Type :=
| O_ct                  (* overflow *)
| NO_ct                 (* not overflow *)
| B_ct                  (* below, not above or equal *)
| NB_ct                 (* not below, above or equal *)
| E_ct                  (* equal, zero *)
| NE_ct                 (* not equal, not zero *)
| BE_ct                 (* below or equal, not above *)
| NBE_ct                (* not below or equal, above *)
| S_ct                  (* sign *)
| NS_ct                 (* not sign *)
| P_ct                  (* parity, parity even *)
| NP_ct                 (* not parity, parity odd *)
| L_ct                  (* less than, not greater than or equal to *)
| NL_ct                 (* not less than, greater than or equal to *)
| LE_ct                 (* less than or equal to, not greater than *)
| NLE_ct                (* not less than or equal to, greater than *).


(* -------------------------------------------------------------------- *)

HB.instance Definition _ := hasDecEq.Build register register_eqb_OK.

HB.instance Definition _ := hasDecEq.Build register_ext register_ext_eqb_OK.

HB.instance Definition _ := hasDecEq.Build xmm_register xmm_register_eqb_OK.

HB.instance Definition _ := hasDecEq.Build rflag rflag_eqb_OK.

HB.instance Definition _ := hasDecEq.Build condt condt_eqb_OK.

(* -------------------------------------------------------------------- *)
Definition registers :=
  [:: RAX; RCX; RDX; RBX; RSP; RBP; RSI; RDI ;
      R8 ; R9 ; R10; R11; R12; R13; R14; R15 ].

Lemma registers_fin_axiom : Finite.axiom registers.
Proof. by case. Qed.

HB.instance Definition _ := Countable.copy register
  (pcan_type (FinIsCount.pickleK registers_fin_axiom)).

HB.instance Definition _ := isFinite.Build register registers_fin_axiom.

(* -------------------------------------------------------------------- *)
Definition regxs :=
  [:: MM0; MM1 ; MM2 ; MM3 ; MM4 ; MM5 ; MM6 ; MM7].

Lemma regxs_fin_axiom : Finite.axiom regxs.
Proof. by case. Qed.

HB.instance Definition _ := Countable.copy register_ext
  (pcan_type (FinIsCount.pickleK regxs_fin_axiom)).

HB.instance Definition _ := isFinite.Build register_ext regxs_fin_axiom.

(* -------------------------------------------------------------------- *)
Definition xmm_registers :=
  [:: XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7; XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15 ].

Lemma xmm_registers_fin_axiom : Finite.axiom xmm_registers.
Proof. by case. Qed.

Lemma mmx_registers_fin_axiom : Finite.axiom regxs.
Proof. by case. Qed.

HB.instance Definition _ := Countable.copy xmm_register
  (pcan_type (FinIsCount.pickleK xmm_registers_fin_axiom)).

HB.instance Definition _ := isFinite.Build xmm_register xmm_registers_fin_axiom.

(* -------------------------------------------------------------------- *)
#[ local ]
Definition rflags := [:: CF; PF; ZF; SF; OF ].

#[ local ]
Lemma rflags_fin_axiom : Finite.axiom rflags.
Proof. by case. Qed.

#[ local ]
HB.instance Definition _ := Countable.copy rflag
  (pcan_type (FinIsCount.pickleK rflags_fin_axiom)).

#[ local ]
HB.instance Definition _ := isFinite.Build rflag rflags_fin_axiom.

(* -------------------------------------------------------------------- *)

#[global]
Instance eqTC_register : eqTypeC register :=
  { ceqP := register_eqb_OK }.

#[global]
Instance finC_register : finTypeC register :=
  { cenumP := registers_fin_axiom }.

Definition register_to_string r : string :=
  match r with
  | RAX => "RAX"
  | RCX => "RCX"
  | RDX => "RDX"
  | RBX => "RBX"
  | RSP => "RSP"
  | RBP => "RBP"
  | RSI => "RSI"
  | RDI => "RDI"
  | R8  => "R8"
  | R9  => "R9"
  | R10 => "R10"
  | R11 => "R11"
  | R12 => "R12"
  | R13 => "R13"
  | R14 => "R14"
  | R15 => "R15"
  end.

#[global]
Instance x86_reg_toS : ToString (lword x86_reg_size) register :=
  { category  := "register"
  ; to_string := register_to_string
  }.

(* -------------------------------------------------------------------- *)
#[global]
Instance eqTC_regx : eqTypeC register_ext :=
  { ceqP := register_ext_eqb_OK }.

#[global]
Instance finC_regx : finTypeC register_ext :=
  { cenumP := regxs_fin_axiom }.

Definition regx_to_string r : string:=
  match r with
  | MM0 => "MM0"
  | MM1 => "MM1"
  | MM2 => "MM2"
  | MM3 => "MM3"
  | MM4 => "MM4"
  | MM5 => "MM5"
  | MM6 => "MM6"
  | MM7 => "MM7"
  end.

#[global]
Instance x86_regx_toS : ToString (lword x86_reg_size) register_ext :=
  { category  := "register"
  ; to_string := regx_to_string
  }.

(* -------------------------------------------------------------------- *)
#[global]
Instance eqTC_xmm_register : eqTypeC xmm_register :=
  { ceqP := xmm_register_eqb_OK }.

#[global]
Instance finC_xmm_register : finTypeC xmm_register :=
  { cenumP := xmm_registers_fin_axiom }.

Definition xreg_to_string r : string :=
  match r with
  | XMM0  => "XMM0"
  | XMM1  => "XMM1"
  | XMM2  => "XMM2"
  | XMM3  => "XMM3"
  | XMM4  => "XMM4"
  | XMM5  => "XMM5"
  | XMM6  => "XMM6"
  | XMM7  => "XMM7"
  | XMM8  => "XMM8"
  | XMM9  => "XMM9"
  | XMM10 => "XMM10"
  | XMM11 => "XMM11"
  | XMM12 => "XMM12"
  | XMM13 => "XMM13"
  | XMM14 => "XMM14"
  | XMM15 => "XMM15"
  end.

#[global]
Instance x86_xreg_toS : ToString (lword x86_xreg_size) xmm_register :=
  { category  := "ymm_register"
  ; to_string := xreg_to_string
  }.

(* -------------------------------------------------------------------- *)

#[global]
Instance eqTC_rflag : eqTypeC rflag :=
  { ceqP := rflag_eqb_OK }.

#[global]
Instance finC_rflag : finTypeC rflag :=
  { cenumP := rflags_fin_axiom }.

Definition rflag_to_string rf : string :=
  match rf with
  | CF => "CF"
  | PF => "PF"
  | ZF => "ZF"
  | SF => "SF"
  | OF => "OF"
  end.

#[global]
Instance x86_rflag_toS : ToString lbool rflag :=
  { category  := "rflag"
  ; to_string := rflag_to_string
  }.

(* -------------------------------------------------------------------- *)

#[global]
Instance eqC_condt : eqTypeC condt :=
  { ceqP := condt_eqb_OK }.

(* -------------------------------------------------------------------- *)

Definition x86_fc_of_cfc (cfc : combine_flags_core) : flag_combination :=
  let vof := FCVar0 in
  let vcf := FCVar1 in
  let vsf := FCVar2 in
  let vzf := FCVar3 in
  match cfc with
  | CFC_B => vcf
  | CFC_E => vzf
  | CFC_L => FCNot (FCEq vof vsf)
  | CFC_BE => FCOr vcf vzf
  | CFC_LE => FCOr (FCNot (FCEq vof vsf)) vzf
  end.

#[global]
Instance x86_fcp : FlagCombinationParams :=
  {
    fc_of_cfc := x86_fc_of_cfc;
  }.


(* -------------------------------------------------------------------- *)
(* x86 has no special immediate conditions. *)
Definition x86_check_CAimm (checker : empty) ws (w : word ws) : bool :=
  match checker with end.

Definition x86_caimm_cond_pp (checker : empty) : string :=
  match checker with end.


#[global]
Instance x86_decl : arch_decl register register_ext xmm_register rflag condt :=
  { reg_size := x86_reg_size
  ; xreg_size := x86_xreg_size
  ; toS_r := x86_reg_toS
  ; toS_rx:= x86_regx_toS
  ; toS_x := x86_xreg_toS
  ; toS_f := x86_rflag_toS
  ; reg_size_neq_xreg_size := refl_equal
  ; ad_rsp := RSP
  ; ad_fcp := x86_fcp
  ; caimm_cond := empty
  ; caimm_cond_eqC := eqTC_empty
  ; caimm_cond_pp := x86_caimm_cond_pp
  ; check_CAimm := x86_check_CAimm
  ; camem_cond := unit (* every address is accepted *)
  ; camem_cond_eqC := eqTC_unit
  ; camem_cond_pp := fun _ => [::]
  ; check_CAmem := fun _ _ => true
  }.

Definition x86_linux_call_conv : calling_convention :=
  let saved := map ARReg [:: RBX; RBP; RSP; R12; R13; R14; R15 ] in
  {| callee_saved   := saved
   ; callee_saved_not_bool := erefl true
   ; callee_saved_has_rsp  := erefl true
   ; syscall_preserved := saved
   ; syscall_preserved_subset := erefl true
   ; call_reg_args  := [:: RDI; RSI; RDX; RCX; R8; R9 ]
   ; call_xreg_args := [:: XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7 ]
   ; call_reg_ret   := [:: RAX; RDX ]
   ; call_xreg_ret  := [:: XMM0; XMM1 ]
   ; call_reg_ret_uniq := erefl true;
  |}.

Definition x86_windows_call_conv : calling_convention :=
  let saved_regs := map ARReg [:: RBX; RBP; RDI; RSI; RSP; R12; R13; R14; R15 ] in
  {| callee_saved   := saved_regs ++
                       map AXReg [:: XMM6; XMM7; XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15]
   ; callee_saved_not_bool := erefl true
   ; callee_saved_has_rsp  := erefl true
     (* XMM6-XMM15 are callee-saved, but a Jasmin xreg is the 256-bit YMM, and
        the upper portions of YMM0-YMM15 are volatile in the Microsoft x64 ABI. *)
   ; syscall_preserved := saved_regs
   ; syscall_preserved_subset := erefl true
   ; call_reg_args  := [:: RCX; RDX; R8; R9 ]
   ; call_xreg_args := [:: XMM0; XMM1; XMM2; XMM3 ]
   ; call_reg_ret   := [:: RAX ]
   ; call_xreg_ret  := [:: XMM0 ]
   ; call_reg_ret_uniq := erefl true;
  |}.

Definition x86_internal_call_conv : internal_calling_convention :=
  {| icall_reg    := [:: RDI; RSI; RDX; RCX; R8; R9; RAX; RBX; RBP; R10; R11; R12; R13; R14; R15]
   ; icall_regx  := [:: MM0; MM1; MM2; MM3; MM4; MM5; MM6; MM7]
   ; icall_xreg   := [:: XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7; XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15]
   ; icall_rflag := [:: CF; PF; ZF; SF; OF]
  |}.

(* -------------------------------------------------------------------- *)
(* The CPUID feature flags that the instructions of x86_instr_decl.v need,
   beyond the x86-64 baseline (which includes SSE and SSE2). *)

#[only(eqbOK)] derive
Variant x86_cpuid_flag : Type :=
  | CPUID_AVX
  | CPUID_AVX2
  | CPUID_BMI1
  | CPUID_BMI2
  | CPUID_ADX
  | CPUID_LZCNT
  | CPUID_POPCNT
  | CPUID_AES
  | CPUID_PCLMULQDQ
  | CPUID_VAES
  | CPUID_VPCLMULQDQ
  | CPUID_RDTSCP
  | CPUID_SHA.

#[global]
Instance eqTC_x86_cpuid_flag : eqTypeC x86_cpuid_flag :=
  { ceqP := x86_cpuid_flag_eqb_OK }.

Definition x86_cpuid_flags : seq x86_cpuid_flag :=
  [:: CPUID_AVX; CPUID_AVX2; CPUID_BMI1; CPUID_BMI2; CPUID_ADX; CPUID_LZCNT;
      CPUID_POPCNT; CPUID_AES; CPUID_PCLMULQDQ; CPUID_VAES; CPUID_VPCLMULQDQ;
      CPUID_RDTSCP; CPUID_SHA ].

Definition x86_cpuid_flag_to_string (f : x86_cpuid_flag) : string :=
  match f with
  | CPUID_AVX => "avx"
  | CPUID_AVX2 => "avx2"
  | CPUID_BMI1 => "bmi1"
  | CPUID_BMI2 => "bmi2"
  | CPUID_ADX => "adx"
  | CPUID_LZCNT => "lzcnt"
  | CPUID_POPCNT => "popcnt"
  | CPUID_AES => "aes"
  | CPUID_PCLMULQDQ => "pclmulqdq"
  | CPUID_VAES => "vaes"
  | CPUID_VPCLMULQDQ => "vpclmulqdq"
  | CPUID_RDTSCP => "rdtscp"
  | CPUID_SHA => "sha"
  end.

(* The processor: the flags it has. *)
Class x86_cpu := { cpu_has : x86_cpuid_flag -> bool }.

(* A processor with every flag. *)
Definition x86_cpu_full : x86_cpu := {| cpu_has := fun _ => true |}.
