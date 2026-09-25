(* -------------------------------------------------------------------- *)
From elpi.apps Require Import derive.std.
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype ssralg.
From mathcomp Require Import word_ssrZ.
From Coq Require Import
  Relation_Operators
  Utf8.

Require Import
  global
  label
  memory_model
  oseq
  sem_type
  strings
  syscall
  utils
  expr
  word.

Require Import
  sopn
  sopn_semi
  flag_combination
  shift_kind
  arm_expand_imm.

(* -------------------------------------------------------------------- *)
(* String representation of architecture components.
 * ToString is a class for types that have a string representation and a
 * particular ltype, such as registers (represented as "RAX", "RSP", etc.
 * with lword U64 being the associated ltype) or flags (represented as "CF",
 * "ZF", with lbool the associated ltype).
 *)
Class ToString (t: ltype) (T: Type) :=
  { category      : string    (* Name of the "register" used to print errors. *)
  ; _finC         : finTypeC T
  ; to_string     : T -> string
  }.

#[global]
Existing Instance _finC.

Definition rtype {t T} `{ToString t T} := t.

(* Immediate-argument conditions.
   Each architecture declares its own type of validity conditions for
   immediate operands: the [caimm_cond] field of [arch_decl] below, together
   with [check_CAimm] to decide whether an immediate word satisfies a
   condition and [caimm_cond_pp] to render the condition in assembly
   generation error messages. Architectures with no special immediate
   conditions (e.g. x86) use [empty]. This keeps each architecture's
   conditions in its own files.

   Memory-argument conditions work the same way: every memory operand
   carries a [camem_cond], and [check_CAmem] decides whether an [address]
   has a shape that the encoding accepts, including whether an address
   relative to the instruction pointer (a global) is accepted. An
   architecture whose instructions accept every address (x86) uses [unit],
   with a checker that always succeeds and an empty description. *)

(* -------------------------------------------------------------------- *)
(* Addresses, for a type of registers and a size of pointers.
 * An address consists of
 *   - A displacement (an immediate value).
 *   - A base (a register).
 *   - A scale.
 *   - An offset (a register).
 * The effective address is displacement + base + offset * scale.
 * An architecture declaration ([arch_decl] below) fixes the register type
 * and the pointer size: [reg_address] and [address] are the instances.
 *)
Section ADDRESS.
Context (reg : Type) (sz : wsize).

Record reg_address_ : Type := mkAddress
  { ad_disp   : word sz
  ; ad_base   : option reg
  ; ad_scale  : nat
  ; ad_offset : option reg
  }.

Variant address_ :=
| Areg of reg_address_ (* Absolute address. *)
| Arip of word sz.     (* Address relative to the instruction pointer. *)

End ADDRESS.

Arguments mkAddress {reg sz}.
Arguments ad_disp {reg sz}.
Arguments ad_base {reg sz}.
Arguments ad_scale {reg sz}.
Arguments ad_offset {reg sz}.
Arguments Areg {reg sz}.
Arguments Arip {reg sz}.

(* -------------------------------------------------------------------- *)
(* Basic architecture declaration.
 * Parameterized by types for registers, extra registers, flags, and conditions.
 *)
Class arch_decl (reg regx xreg rflag cond : Type) :=
  { reg_size : wsize     (* Register size. Also used as pointer size. *)
  ; xreg_size : wsize    (* Extended registers size. *)
  ; cond_eqC : eqTypeC cond
  ; toS_r : ToString (lword reg_size) reg
  ; toS_rx : ToString (lword reg_size) regx
  ; toS_x : ToString (lword xreg_size) xreg
  ; toS_f : ToString lbool rflag
  ; reg_size_neq_xreg_size : reg_size != xreg_size
  ; ad_rsp : reg
  ; ad_fcp : FlagCombinationParams
  ; caimm_cond : Type  (* architecture-specific immediate conditions *)
  ; caimm_cond_eqC : eqTypeC caimm_cond
  ; caimm_cond_pp : caimm_cond -> string  (* for error messages *)
  ; check_CAimm : caimm_cond -> forall ws, word ws -> bool
  ; camem_cond : Type  (* architecture-specific memory-argument conditions *)
  ; camem_cond_eqC : eqTypeC camem_cond
  ; camem_cond_pp : camem_cond -> seq string  (* the accepted shapes, for error messages *)
  ; check_CAmem : camem_cond -> address_ reg reg_size -> bool
  }.

#[global]
Existing Instances cond_eqC toS_r toS_rx toS_x toS_f ad_fcp caimm_cond_eqC
  camem_cond_eqC.

#[export]
Instance arch_pd `{arch_decl} : PointerData := { Uptr := reg_size }.

#[export]
Instance arch_msfsz `{arch_decl} : MSFsize := { msf_size := reg_size }.

Definition mk_ptr `{arch_decl} name :=
  {| vtype := aword Uptr; vname := name; |}.

(* FIXME ARM : Try to not use this projection *)
Definition reg_t   {reg regx xreg rflag cond} `{arch : arch_decl reg regx xreg rflag cond} := reg.
Definition regx_t  {reg regx xreg rflag cond} `{arch : arch_decl reg regx xreg rflag cond} := regx.
Definition xreg_t  {reg regx xreg rflag cond} `{arch : arch_decl reg regx xreg rflag cond} := xreg.
Definition rflag_t {reg regx xreg rflag cond} `{arch : arch_decl reg regx xreg rflag cond} := rflag.
Definition cond_t  {reg regx xreg rflag cond} `{arch : arch_decl reg regx xreg rflag cond} := cond.

(* The addresses of an architecture. *)
Notation reg_address := (reg_address_ reg_t reg_size).
Notation address := (address_ reg_t reg_size).

Notation sem_lt t := (sem_t (eval_ltype t)).
Notation sem_olt t := (sem_ot (eval_ltype t)).
Notation sem_lprod ts tr := (sem_prod (map eval_ltype ts) tr).
Notation sem_ltuple ts := (sem_tuple (map eval_ltype ts)).
Notation sem_ltuple_t ts := (sem_tuple_t (map eval_ltype ts)).

Section DECL.

Context {reg regx xreg rflag cond} `{arch : arch_decl reg regx xreg rflag cond}.

Definition lreg := lword reg_size.
Definition wreg := sem_lt lreg.
Definition lxreg := lword xreg_size.
Definition wxreg := sem_lt lxreg.

Lemma lword_reg_neq_xreg :
  lreg != lxreg.
Proof.
  apply/eqP. move=> []. apply/eqP. exact: reg_size_neq_xreg_size.
Qed.


Definition oeq_reg (x y:option reg_t) :=
  @eq_op (option ceqT_eqType) x y.

Definition reg_address_beq (addr1: reg_address) addr2 :=
  match addr1, addr2 with
  | mkAddress d1 b1 s1 o1, mkAddress d2 b2 s2 o2 =>
    [&& d1 == d2, oeq_reg b1 b2, s1 == s2 & oeq_reg o1 o2]
  end.

Lemma reg_address_eq_axiom : Equality.axiom reg_address_beq.
Proof.
case=> [d1 b1 s1 o1] [d2 b2 s2 o2]; apply: (iffP idP) => /=.
+ by case/and4P ; do 4! move/eqP=> ->.
by case; do 4! move=> ->; rewrite /oeq_reg !eqxx.
Qed.

HB.instance Definition _ := hasDecEq.Build reg_address reg_address_eq_axiom.

(* -------------------------------------------------------------------- *)

Definition address_beq (addr1: address) addr2 :=
  match addr1, addr2 with
  | Areg ra1, Areg ra2 => ra1 == ra2
  | Arip p1, Arip p2   => p1 == p2
  | _, _ => false
  end.

Lemma address_eq_axiom : Equality.axiom address_beq.
Proof.
  by case=> []? []? /=; (constructor || apply: reflect_inj eqP => ?? []).
Qed.

HB.instance Definition _ := hasDecEq.Build address address_eq_axiom.

(* -------------------------------------------------------------------- *)
(* Which 16-bit half of a global address an immediate denotes. *)
#[only(eqbOK)] derive
Variant rip_imm_kind : Type :=
| RipLo16
| RipHi16.

HB.instance Definition _ := hasDecEq.Build rip_imm_kind rip_imm_kind_eqb_OK.

(* The 16-bit halves of an address, as pointer-sized words. *)
Definition lo16 (p : pointer) : pointer := zero_extend Uptr (zero_extend U16 p).
Definition hi16 (p : pointer) : pointer := lo16 (wshr p 16).

Definition rip_imm (k : rip_imm_kind) (p : pointer) : pointer :=
  if k is RipLo16 then lo16 p else hi16 p.

(* -------------------------------------------------------------------- *)
(* Arguments to assembly instructions. *)
Variant asm_arg : Type :=
| Condt  of cond_t
| Imm ws of word ws
| ImmRip of rip_imm_kind & pointer (* Half of an address relative to the
                                      instruction pointer. *)
| Reg    of reg_t
| Regx   of regx_t
| Addr   of address
| XReg   of xreg_t.

Definition asm_args := (seq asm_arg).

Definition is_Condt (a : asm_arg) : option cond_t :=
  if a is Condt c then Some c else None.

Definition asm_arg_beq (a1 a2:asm_arg) :=
  match a1, a2 with
  | Condt t1, Condt t2 => t1 == t2 ::>
  | Imm sz1 w1, Imm sz2 w2 => (sz1 == sz2) && (wunsigned w1 == wunsigned w2)
  | ImmRip k1 p1, ImmRip k2 p2 => (k1 == k2) && (p1 == p2)
  | Reg r1, Reg r2     => r1 == r2 ::>
  | Regx r1, Regx r2   => r1 == r2 ::>
  | Addr a1, Addr a2   => a1 == a2
  | XReg r1, XReg r2   => r1 == r2 ::>
  | _, _ => false
  end.

Definition Imm_inj sz sz' w w' (e: @Imm sz w = @Imm sz' w') :
  ∃ e : sz = sz', eq_rect sz (λ s, (word s)) w sz' e = w' :=
  let 'Logic.eq_refl := e in (ex_intro _ erefl erefl).

Lemma asm_arg_eq_axiom : Equality.axiom asm_arg_beq.
Proof.
  case => [t1 | sz1 w1 | k1 p1 | r1 | r1 | a1 | xr1]
          [t2 | sz2 w2 | k2 p2 | r2 | r2 | a2 | xr2] /=;
    try by (constructor || apply: reflect_inj eqP => ?? []).
  + apply: (iffP idP) => //=.
    + by move=> /andP [] /eqP ? /eqP; subst => /wunsigned_inj ->.
    by move=> /Imm_inj [? ];subst => /= ->;rewrite !eqxx.
  apply: (iffP idP) => //=.
  + by move=> /andP [] /eqP -> /eqP ->.
  by move=> [] -> ->; rewrite !eqxx.
Qed.

HB.instance Definition _ := hasDecEq.Build asm_arg asm_arg_eq_axiom.

(* -------------------------------------------------------------------- *)
(* Writing a large word to register or memory
 * When writing to a register, depending on the instruction,
 * the most significant bits are either preserved or cleared.
 *)
#[only(eqbOK)] derive
Variant msb_flag : Type :=
| MSB_CLEAR
| MSB_MERGE.

HB.instance Definition _ := hasDecEq.Build msb_flag msb_flag_eqb_OK.

(* -------------------------------------------------------------------- *)
(* Implicit arguments.
 * Assembly instructions may have implicit arguments, such as flags if
 * they are set by the instruction.
 *)
Variant implicit_arg : Type :=
| IArflag of rflag_t  (* Implicit flag. *)
| IAreg   of reg_t.   (* Implicit register. *)

(* TODO: can we get rid of this if we add the option to register equality to
   elpi.derive? *)
Definition implicit_arg_beq (i1 i2 : implicit_arg) :=
  match i1, i2 with
  | IArflag f1, IArflag f2 => f1 == f2 ::>
  | IAreg r1, IAreg r2 => r1 == r2 ::>
  | _, _ => false
  end.

Lemma implicit_arg_eq_axiom : Equality.axiom implicit_arg_beq.
Proof.
  by case=> []? []? /=; (constructor || apply: reflect_inj eqP => ?? []).
Qed.

HB.instance Definition _ := hasDecEq.Build implicit_arg implicit_arg_eq_axiom.

(* -------------------------------------------------------------------- *)
(* Address kinds.
 * An address argument may be used in two ways:
 * - To compute the effective address (such as in LEA in x86, or ADR in ARMv7).
 * - To load data from memory.
 *)
Variant addr_kind : Type :=
| AK_compute (* Only compute the address. *)
| AK_mem of aligned (* Compute the address and load from memory. *)
.

(* -------------------------------------------------------------------- *)
(* Argument description.
 * An argument may be either implicit or explicit.
 * Registers may be constrained to a specific one or to avoid a given subset
 * (of the general registers for ACR_subset, of the vector registers for
 * ACR_xsubset).
 *)
Variant arg_constrained_register :=
| ACR_any
| ACR_exact of reg_t
| ACR_vector of xreg_t
| ACR_subset of seq reg_t
| ACR_xsubset of seq xreg_t
.

Variant arg_desc :=
| ADImplicit of implicit_arg
| ADExplicit
    of addr_kind      (* If argument is an address, should it be loaded? *)
     & nat            (* Position of the argument in assembly syntax. *)
     & arg_constrained_register. (* Constraints on valid registers. *)

Definition F  f   := ADImplicit (IArflag f).
Definition R  r   := ADImplicit (IAreg   r).
Definition Ea n   := ADExplicit (AK_mem Aligned) n ACR_any.
Definition Eu n   := ADExplicit (AK_mem Unaligned) n ACR_any.
Definition Ec n   := ADExplicit AK_compute n ACR_any.
Definition Ef n r := ADExplicit (AK_mem Aligned) n (ACR_exact  r).

Definition check_oreg or ai :=
  match or, ai with
  | ACR_exact r, Reg r'  => r == r' ::>
  | ACR_exact _, Imm _ _ => true
  | ACR_exact _, ImmRip _ _ => true
  | ACR_exact _, _       => false
  | ACR_vector x, XReg r => x == r ::>
  | ACR_vector _, _      => false
  | ACR_subset s, Reg r  => r \notin (s : seq ceqT_eqType)
  | ACR_subset _, _      => false
  | ACR_xsubset s, XReg r => r \notin (s : seq ceqT_eqType)
  | ACR_xsubset _, _      => false
  | ACR_any, _           => true
  end.

(* -------------------------------------------------------------------- *)
(* Argument kinds.
 * Types for arguments of assembly instructions.
 *)
Variant arg_kind :=
| CAcond
| CAreg
| CAregx
| CAxmm
| CAmem of camem_cond
| CAimm of option caimm_cond & wsize
| CAimmRip of rip_imm_kind.

(* [caimm_cond] and [camem_cond] are abstract types equipped with an
   [eqTypeC], so the decidable equality is written by hand instead of
   derived. *)
Definition arg_kind_eqb (a1 a2 : arg_kind) : bool :=
  match a1, a2 with
  | CAcond, CAcond
  | CAreg, CAreg
  | CAregx, CAregx
  | CAxmm, CAxmm => true
  | CAmem c1, CAmem c2 => (c1 : ceqT_eqType) == c2
  | CAimm c1 ws1, CAimm c2 ws2 =>
      ((c1 : option ceqT_eqType) == c2) && (ws1 == ws2)
  | CAimmRip k1, CAimmRip k2 => k1 == k2
  | _, _ => false
  end.

Lemma arg_kind_eqb_OK : forall a1 a2, reflect (a1 = a2) (arg_kind_eqb a1 a2).
Proof.
  move=> a1 a2; apply: (iffP idP).
  - case: a1 a2 => [||||c1|c1 ws1|k1] [||||c2|c2 ws2|k2] //=.
    + by move=> /eqP ->.
    + by move=> /andP [/eqP -> /eqP ->].
    by move=> /eqP ->.
  move=> <-; case: a1 => //= *; by rewrite !eqxx.
Qed.

HB.instance Definition _ := hasDecEq.Build arg_kind arg_kind_eqb_OK.

(* An argument position where different argument kinds are allowed is
 * represented by a list of these kinds.
 * For instance, a position taking a register or an immediate is represented
 * by [:: CAreg; CAimm ] : arg_kinds.
 * This is a disjunction of the possible kinds for a position.
*)
Definition arg_kinds := seq arg_kind.

(* Each argument position has a description.
 * For instance [:: a0; a1; a2 ] is a description where the first argument
 * is described by the arg_kind a0, the second by a1 and the third by a2.
 * This is a conjunction of argument descriptions.
 *)
Definition args_kinds := seq arg_kinds.

(* An assembly instruction may take different number of arguments.
 * For instance, an instruction may take two registers, add their values
 * and write to the first, or take three registers, add two and store the
 * result to the third.
 * This is a disjunction of these signatures.
 *)
Definition i_args_kinds := seq args_kinds.

Definition check_arg_kind (a:asm_arg) (cond: arg_kind) :=
  match a, cond with
  | Condt _, CAcond => true
  | Imm sz z, CAimm checker sz' =>
      (sz == sz') && oapp (fun c => check_CAimm c z) true checker
  | ImmRip k _, CAimmRip k' => k == k'
  | Reg _ , CAreg => true
  | Regx _, CAregx => true
  | Addr a, CAmem checker => check_CAmem checker a
  | XReg _, CAxmm   => true
  | _, _ => false
  end.

Definition check_arg_kinds (a:asm_arg) (cond:arg_kinds) :=
  has (check_arg_kind a) cond.

Definition check_args_kinds (a:asm_args) (cond:args_kinds) :=
 all2 check_arg_kinds a cond.

Definition check_i_args_kinds (cond:i_args_kinds) (a:asm_args) :=
  has (check_args_kinds a) cond.

Definition check_arg_dest (ad:arg_desc) (ty:ltype) :=
  match ad with
  | ADImplicit _ => true
  | ADExplicit _ _ _ => ty != lbool
  end.

(* -------------------------------------------------------------------- *)
Variant pp_asm_op_ext :=
  | PP_error
  | PP_name
  | PP_iname   of wsize
  | PP_iname2  of string & wsize & wsize
  | PP_viname  of velem & bool (* long *)
  | PP_viname2 of velem & velem (* source and target element sizes *)
  | PP_ct      of asm_arg.

(* A printed operand, with what its printing needs. *)
Variant pp_arg :=
  | PPa_full  of wsize & asm_arg
    (* an operand printed in the form of this size: w1 / x1, %eax / %rax,
       an immediate, an address *)
  | PPa_vec   of wsize & wsize & asm_arg
    (* a vector register with its arrangement, the size of its lanes and
       the size of the vector: v0.4s, v0.8b, v0.1q *)
  | PPa_lane  of wsize & asm_arg & asm_arg
    (* a vector register and the immediate index of one of its lanes:
       v0.s[2] *)
  | PPa_shift of string & asm_arg
    (* an immediate shift amount with the shift name: lsl #3 *)
  | PPa_list  of wsize & wsize & seq asm_arg.
    (* a list of vector registers with their arrangement: { v1.16b } *)

(* Operands printed in the forms of the given sizes. *)
Definition pp_fulls (szs : seq wsize) (args : asm_args) : seq pp_arg :=
  map (fun p => PPa_full p.1 p.2) (zip szs args).

Record pp_asm_op := mk_pp_asm_op {
  pp_aop_name : string;
  pp_aop_ext  : pp_asm_op_ext;
  pp_aop_args : seq pp_arg;
}.

(* The shape of a printed operand: it takes its arguments from the head of
   the argument list and says how they are printed (see [pp_arg]). *)
Definition pp_shape := asm_args -> option (pp_arg * asm_args).

Definition pp_full (sz : wsize) : pp_shape := fun args =>
  if args is a :: args then Some (PPa_full sz a, args) else None.

(* A vector register with its arrangement, lanes of [ve] bits in a vector
   of [sz] bits: the lanes of a [velem] ([v0.4s]), or the whole register
   for the 128-bit result of the polynomial multiplication ([v0.1q]). *)
Definition pp_vec (ve : wsize) (sz : wsize) : pp_shape := fun args =>
  if args is a :: args then Some (PPa_vec ve sz a, args) else None.

Definition pp_shift (sk : shift_kind) : pp_shape := fun args =>
  if args is a :: args
  then Some (PPa_shift (string_of_shift_kind sk) a, args)
  else None.

(* A vector register and the index of one of its lanes, which follows it. *)
Definition pp_lane (ve : wsize) : pp_shape := fun args =>
  if args is r :: i :: args then Some (PPa_lane ve r i, args) else None.

(* A single vector register, printed as a list. *)
Definition pp_reglist (ve : wsize) (sz : wsize) : pp_shape := fun args =>
  if args is a :: args then Some (PPa_list ve sz [:: a ], args) else None.

Fixpoint pp_shapes (shapes : seq pp_shape) (args : asm_args) : seq pp_arg :=
  if shapes is s :: shapes then
    if s args is Some (a, args) then a :: pp_shapes shapes args else [::]
  else [::].

(* An instruction whose operands are printed with the given shapes. *)
Definition pp_op_shapes
  (name : string) (shapes : seq pp_shape) (args : asm_args) : pp_asm_op :=
  {|
    pp_aop_name := name;
    pp_aop_ext := PP_name;
    pp_aop_args := pp_shapes shapes args;
  |}.

(* The shifted-register form of an instruction: the operands of [pp] on the
   first [n] arguments, then the other arguments as shift amounts with the
   name of the shift ([lsl #3]). *)
Definition pp_append_shift
  (sk : shift_kind) (n : nat) (pp : asm_args -> pp_asm_op) (args : asm_args) :
  pp_asm_op :=
  let p := pp (take n args) in
  {|
    pp_aop_name := pp_aop_name p;
    pp_aop_ext := pp_aop_ext p;
    pp_aop_args := pp_aop_args p ++ map (PPa_shift (string_of_shift_kind sk)) (drop n args);
  |}.

(* -------------------------------------------------------------------- *)
(* Instruction descriptions. *)

Record instr_desc_t := {
  (* Info for architecture semantics. *)
  (* This field allows to ensure the validity of the instruction,
     it is usefull when the type asm_op allow to encode more instructions than the real existing one *)
  id_valid : bool;
  (* When writing a smaller value to a register, keep or clear old bits? *)
  id_msb_flag   : msb_flag;
  (* Types of input arguments. *)
  id_tin        : seq ltype;
  (* Description of input arguments. *)
  id_in         : seq arg_desc;
  (* Types of output arguments. *)
  id_tout       : seq ltype;
  (* Description of output arguments. *)
  id_out        : seq arg_desc;
  (* Total semantics: no error can be raised and the boolean outputs are plain
     booleans (no [None]); the semantics of the instruction is obtained from it
     by [mk_semi], see [id_semi] below. *)
  id_semi_total : sem_lprod id_tin (sem_ltuple_t id_tout);
  (* Possible signatures for an instruction. *)
  id_args_kinds : i_args_kinds;
  (* Number of explicit arguments in assembly syntax. *)
  id_nargs      : nat;
  (* Info for jasmin *)
  id_eq_size    : (size id_in == size id_tin) && (size id_out == size id_tout);
  id_str_jas    : unit -> string;
  id_check_dest : all2 check_arg_dest id_out id_tout;
  id_safe       : seq safety_cond;
  (* The error raised when one of the safety conditions does not hold. *)
  id_err        : error;
  (* One initialisation condition per output: the output is defined exactly
     when its condition holds on the arguments. *)
  id_init       : seq safety_cond;
  (* Whether the instruction has data operand independent timing, i.e. belongs
     to the DOIT (Intel) / DIT (ARM) subsets of instructions. *)
  id_doit       : doit_t;
  id_pp_asm     : asm_args -> pp_asm_op;
  (* Extra properties ensuring that previous information are consistent:
     the safety and initialisation conditions are well typed, there is one
     initialisation condition per output, and the error is not a type error *)
  id_wf         : [&& all (safety_cond_wt (map eval_ltype id_tin)) id_safe,
                      all (safety_cond_wt (map eval_ltype id_tin)) id_init,
                      ssrnat.eqn (size id_init) (size id_tout) & ~~ is_ErrType id_err];
  (* See [i_init_dflt] in sopn.v. *)
  id_init_dflt  : init_dflt (map eval_ltype id_tin) (map eval_ltype id_tout) id_init id_semi_total;
}.

(* Semantics of an instruction (only deals with values): the safety conditions
   are checked on the arguments, then the total semantics is filtered by the
   initialisation conditions, one per output. *)
Definition id_semi {sm : SemMode} (d : instr_desc_t) :
    sem_lprod d.(id_tin) (exec (sem_ltuple d.(id_tout))) :=
  mk_semi (map ICond d.(id_safe)) d.(id_err) d.(id_init) d.(id_semi_total).

(* -------------------------------------------------------------------- *)
(* Architecture operand declaration. *)
Class asm_op_decl (asm_op: Type) :=
  { _eqT          : eqTypeC asm_op
  ; instr_desc_op : asm_op -> instr_desc_t
  ; prim_string   : list (string * prim_constructor asm_op)
  }.

#[global]
Existing Instance _eqT.

Definition asm_op_t' {asm_op} {asm_op_d : asm_op_decl asm_op} := asm_op.
(* We extend [asm_op] in order to deal with msb flags *)

Definition asm_op_msb_t_gen (asm_op : Type) :=
  (option wsize * asm_op)%type.

Definition asm_op_msb_t {asm_op} {asm_op_d : asm_op_decl asm_op} :=
  asm_op_msb_t_gen asm_op.

Context `{asm_op_d : asm_op_decl}.

Definition extend_size (ws: wsize) (t:ltype) :=
  match t with
  | lword ws' => if (ws' <= ws)%CMP then lword ws else lword ws'
  | _ => t
  end.

Definition wextend_size (ws: wsize) (t:ltype) : sem_olt t -> sem_olt (extend_size ws t) :=
  match t return sem_olt t -> sem_olt (extend_size ws t) with
  | lword ws' =>
    fun (w: word ws') =>
    match (ws' <= ws)%CMP as b return sem_olt (if b then lword ws else lword ws') with
    | true => zero_extend ws w
    | false => w
    end
  | _ => fun x => x
  end.

Fixpoint extend_tuple (ws:wsize) (id_tout : list ltype) (t: sem_ltuple id_tout) :
   sem_ltuple (map (extend_size ws) id_tout) :=
 match id_tout return sem_ltuple id_tout -> sem_ltuple (map (extend_size ws) id_tout) with
 | [::] => fun _ => tt
 | t :: ts =>
   match ts return
     (sem_ltuple ts -> sem_ltuple (map (extend_size ws) ts)) ->
     sem_ltuple (t::ts) -> sem_ltuple (map (extend_size ws) (t::ts)) with
   | [::] => fun rec_ x => wextend_size ws x
   | t'::ts'    => fun rec_ p => (wextend_size ws p.1, rec_ p.2)
   end (@extend_tuple ws ts)
 end t.

(* Total counterparts of [wextend_size] and [extend_tuple]: the same
   zero-extension, on tuples whose boolean components are plain booleans. *)
Definition wextend_size_t (ws: wsize) (t:ltype) : sem_lt t -> sem_lt (extend_size ws t) :=
  match t return sem_lt t -> sem_lt (extend_size ws t) with
  | lword ws' =>
    fun (w: word ws') =>
    match (ws' <= ws)%CMP as b return sem_lt (if b then lword ws else lword ws') with
    | true => zero_extend ws w
    | false => w
    end
  | _ => fun x => x
  end.

Fixpoint extend_tuple_t (ws:wsize) (id_tout : list ltype) (t: sem_ltuple_t id_tout) :
   sem_ltuple_t (map (extend_size ws) id_tout) :=
 match id_tout return sem_ltuple_t id_tout -> sem_ltuple_t (map (extend_size ws) id_tout) with
 | [::] => fun _ => tt
 | t :: ts =>
   match ts return
     (sem_ltuple_t ts -> sem_ltuple_t (map (extend_size ws) ts)) ->
     sem_ltuple_t (t::ts) -> sem_ltuple_t (map (extend_size ws) (t::ts)) with
   | [::] => fun rec_ x => wextend_size_t ws x
   | t'::ts'    => fun rec_ p => (wextend_size_t ws p.1, rec_ p.2)
   end (@extend_tuple_t ws ts)
 end t.

Fixpoint apply_lprod (A B : Type) (f : A -> B) (ts:list Type) : lprod ts A -> lprod ts B :=
  match ts return lprod ts A -> lprod ts B with
  | [::] => fun a => f a
  | t :: ts' => fun g x => apply_lprod f (g x)
  end.

Lemma extend_size_eq_size ws (id_in id_out : list arg_desc) (id_tin id_tout : list ltype) :
  ((size id_in == size id_tin) && (size id_out == size id_tout)) ->
  ((size id_in == size id_tin) && (size id_out == size (map (extend_size ws) id_tout))).
Proof. by rewrite size_map. Qed.

Lemma extend_size_check_dest ws (id_out : list arg_desc) (id_tout : list ltype) :
  all2 check_arg_dest id_out id_tout ->
  all2 check_arg_dest id_out (map (extend_size ws) id_tout).
Proof.
  elim: id_out id_tout => [ | a id_out hrec] [ | t id_tout] //=.
  move=> /andP [+ /hrec ->]; rewrite andbT.
  case: t => // ws'.
  by rewrite /extend_size /check_arg_dest; case: a => //; case: ifP.
Qed.

Lemma extend_size_wf ws (id_tin id_tout : list ltype) (safe init : seq safety_cond) err :
  [&& all (safety_cond_wt (map eval_ltype id_tin)) safe,
      all (safety_cond_wt (map eval_ltype id_tin)) init,
      ssrnat.eqn (size init) (size id_tout) & ~~ is_ErrType err] ->
  [&& all (safety_cond_wt (map eval_ltype id_tin)) safe,
      all (safety_cond_wt (map eval_ltype id_tin)) init,
      ssrnat.eqn (size init) (size (map (extend_size ws) id_tout)) & ~~ is_ErrType err].
Proof. by rewrite size_map. Qed.

(* [extend_tuple_t] only changes words, [dflt_mask_tuple] only booleans. *)
Lemma extend_dflt_mask_tuple ws tout mask (t : sem_ltuple_t tout) :
  dflt_mask_tuple (map eval_ltype (map (extend_size ws) tout)) mask (extend_tuple_t ws t)
  = extend_tuple_t ws (dflt_mask_tuple (map eval_ltype tout) mask t).
Proof.
  have hot : forall t1 b (x : sem_lt t1),
    dflt_ot b (wextend_size_t ws x) = wextend_size_t ws (dflt_ot b x).
  + by case => //= ws1 b w; case: (ws1 <= ws)%CMP.
  elim: tout mask t => // t1 tout hrec mask t.
  case: tout hrec t => [ | t2 tout] hrec t; first by apply hot.
  by case: t => x ts /=; congr pair; [apply hot | apply hrec].
Qed.

Definition is_not_CAmem (cond : arg_kind) :=
  match cond with
  | CAmem _ => false
  | _ => true
  end.

Definition exclude_mem_args_kinds (d : arg_desc) (cond : args_kinds) :=
  match d with
  | ADExplicit _ i _ =>
    mapi (fun k c => if k == i then filter is_not_CAmem c else c) cond
  | _ => cond
  end.

Definition exclude_mem_i_args_kinds (d : arg_desc) (cond : i_args_kinds) : i_args_kinds :=
  map (exclude_mem_args_kinds d) cond.

(* Remark: if the cast is explicit and do nothing then this code will reject store in memory
   while assembly accepts it.
   It is our choice... *)

Definition exclude_mem_aux (cond : i_args_kinds) (d : seq arg_desc) :=
  foldl (fun cond d => exclude_mem_i_args_kinds d cond) cond d.

Definition is_nil {T:Type} (l : seq T) :=
  if l is [::] then true else false.

Definition exclude_mem (cond : i_args_kinds) (d : seq arg_desc) : i_args_kinds :=
  filter (fun c => ~~ has is_nil c) (exclude_mem_aux cond d).

(* An extension of [instr_desc] that deals with msb flags *)

Definition extend_sem {tin tout : seq ltype} ws
  (semi : sem_lprod tin (exec (sem_ltuple tout))) : sem_lprod tin (exec (sem_ltuple (map (extend_size ws) tout))) :=
  apply_lprod (Result.map (@extend_tuple ws tout)) semi.

Definition extend_sem_t {tin tout : seq ltype} ws
  (f : sem_lprod tin (sem_ltuple_t tout)) :
    sem_lprod tin (sem_ltuple_t (map (extend_size ws) tout)) :=
  sem_prod_app f (@extend_tuple_t ws tout).

Lemma extend_size_init_dflt ws (id_tin id_tout : list ltype) init (f : sem_lprod id_tin (sem_ltuple_t id_tout)) :
  init_dflt (map eval_ltype id_tin) (map eval_ltype id_tout) init f ->
  init_dflt (map eval_ltype id_tin) (map eval_ltype (map (extend_size ws) id_tout)) init
    (extend_sem_t ws f).
Proof. by apply: init_dflt_aux_sem_prod_app => vs t h; rewrite extend_dflt_mask_tuple h. Qed.

Definition can_zeroextend (d:instr_desc_t) :=
  (d.(id_msb_flag) == MSB_CLEAR).

Definition instr_desc (o:asm_op_msb_t) : instr_desc_t :=
  let (ws, o) := o in
  let d := instr_desc_op o in
  if ws is Some ws then
    let valid := can_zeroextend d in
    let tout := map (extend_size ws) d.(id_tout) in
    {| id_valid      := d.(id_valid) &&
          (* We reject the operator if the msb flag is not msb_clear
             or if the cast (the extend_size) has no effect on the output type *)
          (valid && (tout != d.(id_tout)));
       id_msb_flag   := d.(id_msb_flag);
       id_tin        := d.(id_tin);
       id_in         := d.(id_in);
       id_tout       := tout;
       id_out        := d.(id_out);
       id_semi_total := extend_sem_t ws d.(id_semi_total);
       id_args_kinds := exclude_mem d.(id_args_kinds) d.(id_out) ;
       id_nargs      := d.(id_nargs);
       id_eq_size    := extend_size_eq_size ws d.(id_eq_size);
       id_str_jas    := d.(id_str_jas);
       id_check_dest := extend_size_check_dest ws d.(id_check_dest);
       id_safe       := d.(id_safe);
       id_err        := d.(id_err);
       (* [extend_size] does not change the boolean outputs, hence the
          initialisation conditions are unchanged *)
       id_init       := d.(id_init);
       id_doit       := d.(id_doit);
       id_pp_asm     := d.(id_pp_asm);
       id_wf         := extend_size_wf ws d.(id_wf);
       id_init_dflt  := extend_size_init_dflt ws d.(id_init_dflt);
    |}
  else
    d.

(* -------------------------------------------------------------------- *)
(* Assembly language. *)
Variant asm_i_r : Type :=
  | ALIGN
  | LABEL of label_kind & label
  | STORELABEL of reg_t & label (* Store the address of a local label *)
  (* Jumps *)
  | JMP    of remote_label (* Direct jump *)
  | JMPI   of asm_arg (* Indirect jump, arm : BX *)
  | Jcc    of label & cond_t  (* Conditional jump *)
  (* Functions *)
  | JAL of reg_t & remote_label (* Direct jump; return address is saved in a register *)
  | CALL of remote_label (* Direct jump; return address is saved at the top of the stack *)
  | POPPC (* Pop a destination from the stack and jump there, arm : POP PC, x86 : RET *)
  (* Instructions exposed at source-level *)
  | AsmOp  of asm_op_t' & asm_args
  | SysCall of syscall_t
  | Declassify_val of ltype & asm_arg
  | Declassify_mem of Z & address.

Record asm_i : Type := MkAI { asmi_ii : instr_info; asmi_i : asm_i_r }.

Definition asm_code := seq asm_i.

(* Any register, used for function arguments and returned values. *)
Variant asm_typed_reg :=
  | ARReg of reg_t
  | ARegX of regx_t
  | AXReg of xreg_t
  | ABReg of rflag_t.
Notation asm_typed_regs := (seq asm_typed_reg).

Definition asm_typed_reg_beq r1 r2 :=
  match r1, r2 with
  | ARReg r1, ARReg r2 => r1 == r2 ::>
  | ARegX r1, ARegX r2 => r1 == r2 ::>
  | AXReg r1, AXReg r2 => r1 == r2 ::>
  | ABReg r1, ABReg r2 => r1 == r2 ::>
  | _       , _        => false
  end.

Lemma asm_typed_reg_eq_axiom : Equality.axiom asm_typed_reg_beq.
Proof. case => r1 [] r2 /=; try by (constructor || apply: reflect_inj eqP => ?? []). Qed.

HB.instance Definition _ := hasDecEq.Build asm_typed_reg asm_typed_reg_eq_axiom.

(* -------------------------------------------------------------------- *)
(* Function declaration                                                 *)

Record asm_fundef := XFundef
  { asm_fd_align : wsize
  ; asm_fd_arg   : asm_typed_regs
  ; asm_fd_body  : asm_code
  ; asm_fd_res   : asm_typed_regs
  ; asm_fd_export: bool
  ; asm_fd_total_stack: Z
  ; asm_fd_align_args : seq wsize
  ; asm_fd_info  : fun_info
  }.

Record asm_prog : Type :=
  { asm_globs : seq u8
  ; asm_glob_names : seq (var * wsize * Z)
  ; asm_funcs : seq (funname * asm_fundef)
  }.

(* -------------------------------------------------------------------- *)
(* Calling Convention                                                   *)

Definition is_ABReg r :=
  match r with
  | ABReg _ => true
  | _ => false
  end.

Class calling_convention :=
  { callee_saved   : seq asm_typed_reg
  ; callee_saved_not_bool : all (fun r => ~~is_ABReg r) callee_saved
  ; callee_saved_has_rsp  : ARReg ad_rsp \in callee_saved
    (* The registers that a system call (a call to an external function, e.g.
       randombytes) is assumed to preserve. A register is either preserved in
       full or not at all here, so a register that the ABI preserves only in
       part must be left out. *)
  ; syscall_preserved : seq asm_typed_reg
  ; syscall_preserved_subset :
      all (fun r => r \in callee_saved) syscall_preserved
  ; call_reg_args  : seq reg_t
  ; call_xreg_args : seq xreg_t
  ; call_reg_ret   : seq reg_t
  ; call_xreg_ret  : seq xreg_t
  ; call_reg_ret_uniq : uniq (T:= @ceqT_eqType _ _) call_reg_ret
  }.

Definition get_ARReg (a:asm_typed_reg) :=
  match a with
  | ARReg r => Some r
  | _ => None
  end.

Definition get_ARegX (a:asm_typed_reg) :=
  match a with
  | ARegX r => Some r
  | _ => None
  end.

Definition get_AXReg (a:asm_typed_reg) :=
  match a with
  | AXReg r => Some r
  | _ => None
  end.

Definition check_list {T} {eqc : eqTypeC T} (get : asm_typed_reg -> option T) (l:asm_typed_regs) (expected:seq T) :=
  let r := pmap get l in
  (r : seq (@ceqT_eqType T eqc)) == take (size r) expected.

Definition check_call_conv {call_conv:calling_convention} (fd:asm_fundef) :=
  implb fd.(asm_fd_export)
    [&& check_list get_ARReg fd.(asm_fd_arg) call_reg_args,
        check_list get_AXReg fd.(asm_fd_arg) call_xreg_args,
        check_list get_ARReg fd.(asm_fd_res) call_reg_ret &
        check_list get_AXReg fd.(asm_fd_res) call_xreg_ret].


Class internal_calling_convention :=
  { icall_reg   : seq reg_t
  ; icall_regx  : seq regx_t
  ; icall_xreg  : seq xreg_t
  ; icall_rflag : seq rflag_t
  }.

(* Registers that a linker-inserted veneer (a long-branch thunk) may destroy
   between a call and its callee.  A veneer is synthesised when the caller and
   the callee may end up far apart, which under -function-sections is the case
   for every call internal to a compilation unit; it runs after the call
   instruction has recorded the return address and before the first
   instruction of the callee.  These are the ABI's intra-procedure-call
   scratch registers: r12 on ARM, x16/x17 on AArch64; on x86-64 and RISC-V no
   veneer is synthesised and the list is empty.

   This is the ONE source of truth for the veneer: the assembly semantics
   havocs exactly these registers at a call (arch_sem.veneer_kill) and the
   middle end's [one_varmap.call_kill] is this list mapped through [to_var]
   (asm_gen.veneer_i).  It is deliberately NOT a field of
   [calling_convention], because it is gated by an option: the driver passes
   the empty list unless the functions are laid out in sections of their own.
   With the option off, every function of the unit lies in the one text
   section, in emission order, and the linker synthesises a veneer only when
   the callee is out of the range of a direct branch (16 MB for a Thumb-2 BL,
   128 MB for an A64 BL), so the empty list is sound as long as the code of a
   unit stays below that size. This is assumed, not checked.
   It lives here and not next to the semantics in arch_sem.v, because
   asm_gen.v -- where the [one_varmap] instance is built, next to [ovm_i] --
   must see it and does not (and should not) depend on the machine
   semantics. *)
Class veneer_regs_info := { veneer_regs : seq reg_t }.

End DECL.

Section ENUM.
  Context `{arch : arch_decl}.

  Definition registers : seq reg_t := cenum.

  Definition registerxs : seq regx_t := cenum.

  Definition xregisters : seq xreg_t := cenum.

  Definition rflags : seq rflag_t := cenum.
End ENUM.

(* -------------------------------------------------------------------- *)
(* Flag values. *)
#[only(eqbOK)] derive
Variant rflagv := Def of bool | Undef.

HB.instance Definition _ := hasDecEq.Build rflagv rflagv_eqb_OK.

(* -------------------------------------------------------------------- *)
(* Assembly declaration. *)

Class asm (reg regx xreg rflag cond asm_op: Type) :=
  { _arch_decl   : arch_decl reg regx xreg rflag cond
  ; _asm_op_decl : asm_op_decl asm_op
  ; eval_cond   : (reg_t -> word reg_size) -> (rflag_t -> exec bool) -> cond_t -> exec bool
  }.

#[global]
Existing Instances _arch_decl _asm_op_decl.
