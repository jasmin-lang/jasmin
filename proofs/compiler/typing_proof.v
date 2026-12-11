(* ** Imports and settings *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat all_ssreflect.
From Coq Require Import ZArith Uint63.
Require Import values sopn pseudo_operator expr psem compiler_util word sem_op_typed_facts.

Require Export type_checking.
Local Open Scope seq_scope.

(* -------------------------------------------------------------------------- *)
(* Generic lemmas about the error monad *)

Lemma rbind_noerrty eT aT bT (m : result eT aT) (f : aT -> result eT bT) (e : eT) :
  m <> Error e ->
  (forall a, m = ok a -> f a <> Error e) ->
  (Let a := m in f a) <> Error e.
Proof.
  case: m => [a|e'] /= hm hf //=.
  - by apply hf.
  - congruence.
Qed.

Lemma mapM_noerrty {aT bT} (f : aT -> result error bT) l :
  (forall a, List.In a l -> f a <> Error ErrType) ->
  mapM f l <> Error ErrType.
Proof.
  elim: l => [|a l' IH] Hnoerr //=.
  apply rbind_noerrty => [|b _] //=.
  - apply Hnoerr, List.in_eq.
  - apply rbind_noerrty => [| _bs] //=.
    apply IH => a' HIn. by apply/Hnoerr/(List.in_cons a).
Qed.

Lemma foldM_noerrty {aT bT} (f : aT -> bT -> result error bT) l b0:
  (forall a b, f a b <> Error ErrType) ->
  foldM f b0 l <> Error ErrType.
Proof.
  elim: l b0 => [|a l IH b0 Hf] //=.
  apply rbind_noerrty => [|? _] //. by apply IH.
Qed.

Lemma fold2P {aT bT eT : Type} (err : eT) (f : aT -> bT -> unit -> result eT unit) la lb :
  fold2 err f la lb tt = ok tt <->
  List.Forall2 (fun a b => f a b tt = ok tt) la lb.
Proof.
  split.
  - elim: la lb => [|a la ih] [|b lb] //=.
    t_xrbindP => Hab /ih Hlalb //=. by apply: List.Forall2_cons.
  - elim: la lb => [ |a la ih] [|b lb] //=.
    1-2: by move=> /List_Forall2_inv Hf.
    - move=> /List_Forall2_inv [Hf HF].
      rewrite Hf /=. exact: ih HF.
Qed.

Lemma fold2_noerrty {aT bT sT} (R : aT -> bT -> Prop)
      (f : aT -> bT -> sT -> result error sT) la lb s :
  List.Forall2 R la lb ->
  (forall a b s, R a b -> f a b s <> Error ErrType) ->
  fold2 ErrType f la lb s <> Error ErrType.
Proof.
  move=> hfor hf; elim: hfor s => {la lb} [|a b la lb hab _ ih] s //=.
  apply: rbind_noerrty => [|s' _]; first exact: hf _ _ _ hab.
  exact: ih.
Qed.

Lemma fold2_In {aT bT eT : Type} (err : eT) (f : aT -> bT -> unit -> result eT unit) la lb a :
  fold2 err f la lb tt = ok tt ->
  List.In a la ->
  exists2 b, List.In b lb & f a b tt = ok tt.
Proof.
  move=> /fold2P HForall2.
  elim: HForall2 => [//| a' b' la' lb' Hfb' _ IH] /= -[<-|/IH [b HInb Hfb]].
  - by exists b'; [left|].
  - by exists b; [right|].
Qed.

Lemma Forall2_mapM2_noerrty {aT bT cT} (R : aT -> bT -> Prop) (f : aT -> bT -> result error cT) la lb :
  List.Forall2 R la lb ->
  (forall a b, R a b -> f a b <> Error ErrType) ->
  mapM2 ErrType f la lb <> Error ErrType.
Proof.
  elim => {la lb} //= a b la lb hR _ ih hf.
  apply: rbind_noerrty => [| ? _]; first exact: hf.
  apply: rbind_noerrty => //; exact: ih.
Qed.

Lemma In_rev {A : Type} (x : A) (l : seq A) : List.In x l -> List.In x (rev l).
Proof.
  elim: l => //= a l ih [<- | /ih h]; rewrite rev_cons -cats1 List.in_app_iff.
  - by right; left.
  by left.
Qed.


Section WITH_PARAMS.

#[local] Existing Instance nosubword.
#[local] Existing Instance progUnit.
#[local] Existing Instance indirect_c.
#[local] Existing Instance sCP_unit.
#[local] Existing Instance withassert.
#[local] Existing Instance do_enforce_defined_variables.

Context
  {asm_op syscall_state : Type}
  {ep  : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}.

Section GLOBALS.

Context {gd : glob_decls}.

Notation check_var      := (check_var gd).
Notation ty_expr        := (ty_expr gd).
Notation check_expr     := (check_expr gd).
Notation check_exprs    := (check_exprs gd).
Notation ty_get_set     := (ty_get_set gd).
Notation ty_get_set_sub := (ty_get_set_sub gd).
Notation ty_load_store  := (ty_load_store gd).
Notation ty_lval        := (ty_lval gd).
Notation check_lval     := (check_lval gd).
Notation check_lvals    := (check_lvals gd).
Notation check_eassert  := (check_eassert gd).
Notation check_instr    := (check_instr gd).
Notation check_contract := (check_contract gd).
Notation check_fun      := (check_fun gd).

(* get_fun lemmas *)

Lemma get_fun_In (fds : ufun_decls) fn f :
  get_fun fds fn = ok f -> List.In (fn, f) fds.
Proof.
  rewrite /get_fun/o2r/get_fundef.
  case Hf: (assoc _ _) => [g | ] // [<-].
  apply: assoc_mem' Hf.
Qed.

Lemma get_funP fds fn f:
  get_fun fds fn = ok f ->
  get_fundef fds fn = Some f.
Proof.
  rewrite /get_fun/o2r. by case: get_fundef => // a [<-].
Qed.

Lemma get_fun_eq fds fn fd fd':
  get_fun fds fn = ok fd ->
  get_fun fds fn = ok fd' ->
  fd = fd'.
Proof.
  move => /get_funP H1 /get_funP.
  rewrite H1. congruence.
Qed.

(* Inversion lemmas for the type checker *)

Lemma check_typeP err te ty : check_type err te ty = ok tt -> subatype ty te.
Proof. by rewrite /check_type/assert; case: ifP => // /negbFE. Qed.

Lemma check_ptrP e t :
  check_ptr e t = ok tt ->
  exists2 ws, t = aword ws & (Uptr <= ws)%CMP.
Proof.
  by rewrite /check_ptr => /check_typeP;
  case: t => // ws ?; exists ws.
Qed.

Lemma check_arrayP x t :
  check_array x t = ok tt ->
  exists ws n, t = aarr ws n.
Proof.
  by rewrite /check_array;
  case: t => // ws n _ ; exists ws, n.
Qed.

Lemma check_varP x :
  check_var x = ok tt ->
  is_lvar x = false ->
  exists ga, assoc gd (gv x) = Some ga.
Proof.
  rewrite /check_var /get_global_value => H Hlv.
  move: H; rewrite Hlv.
  by case: (assoc gd (gv x)) => [ga|] // _; exists ga.
Qed.

Lemma ty_gvarP v t:
  ty_gvar (mk_lvar v) = t ->
  subctype (eval_atype (vtype v)) (eval_atype t).
Proof.
  by rewrite /ty_gvar /ty_var /= => ->.
Qed.

Lemma check_global_declP (g : glob_decl) :
  check_global_decl g = ok tt ->
  type_of_val (gv2val g.2) = eval_atype (vtype g.1).
Proof.
  rewrite /check_global_decl. case: g => x [ws w | len a] /=;
    by case: (vtype x) => //= >; case: ifP => // /eqP ->.
Qed.

Lemma check_lvalsP xs tys :
  check_lvals xs tys = ok tt <-> List.Forall2 (fun x ty => check_lval x ty = ok tt) xs tys.
Proof. exact: fold2P. Qed.

Lemma check_lvalP x ty :
  check_lval x ty = ok tt ->
  exists2 tx, ty_lval x = ok tx & subatype tx ty.
Proof.
  rewrite /check_lval/ty_lval.
  case: x => [? tx Hchk | v Hchk| ??? e | ????? | ?????] //=.
  - exists tx => //. exact: check_typeP Hchk.
  - exists (ty_var v) => //. exact: check_typeP Hchk.
  - t_xrbindP => te Htyls Hchkty. exists te => //. exact: check_typeP Hchkty.
  - t_xrbindP => te Htygs Hchkty. exists te => //. exact: check_typeP Hchkty.
  - t_xrbindP => te Htygs Hchkty. exists te => //. exact: check_typeP Hchkty.
Qed.

Lemma check_lvals_vars_subctype (xs : seq var_i) tys :
  check_lvals (map Lvar xs) tys = ok tt ->
  List.Forall2 (fun x cty => subctype (eval_atype (ty_var x)) cty) xs (map eval_atype tys).
Proof.
  move=> /check_lvalsP HF.
  have HF' : List.Forall2 (fun x ty => subatype (ty_var x) ty) xs tys.
  - apply: (Forall2_trans _ (map_Forall2 Lvar xs) HF).
    by move=> x v ty <- /check_lvalP [tx [-> ?]].
  apply: (Forall2_trans _ HF' (map_Forall2 eval_atype tys)) => aty v cty Hsuba <-.
  by apply: subatype_subctype.
Qed.

Lemma check_funsP fn fd fns:
  allM (check_fun fns) (rev fns) = ok tt ->
  get_fun fns fn = ok fd ->
  [/\ check_lvals (map Lvar (f_params fd)) (f_tyin fd) = ok tt,
       check_exprs (map (Pvar \o mk_lvar) (f_res fd)) (f_tyout fd) = ok tt,
       check_cmd check_instr fns (f_body fd) = ok tt
     & oapp (check_contract (f_tyin fd) (f_tyout fd)) (ok tt) (f_contract fd) = ok tt ].
Proof.
  move=> Hfns hget. move: (allMP (In_rev (get_fun_In hget)) Hfns). rewrite /check_fun.
  by t_xrbindP => h1 h2 h3 h4 _.
Qed.

Lemma check_exprsP es tys :
  check_exprs es tys = ok tt ->
  exists2 tes, mapM ty_expr es = ok tes & List.Forall2 subatype tys tes.
Proof.
  rewrite /check_exprs /check_exprs_ => /fold2P.
  elim => [ | e ty es' tys' Hchk _ [tes Htes Hsubs]]; first by exists [::].
  move: Hchk; rewrite /check_expr_; t_xrbindP => te Hte /check_typeP Hsub.
  exists (te :: tes); first by rewrite /= Hte /= Htes.
  by constructor.
Qed.

(* Lemmas about values, conversions and primitive operations that never fail with ErrType *)

Lemma of_val_noerrty t v :
  subctype t (type_of_val v) ->
  of_val t v <> Error ErrType.
Proof.
  case: v => [b|z|len a|ws w|[||n|ws] ht'] /=; case: t => //=.
  - by move=> z /eqP [->]; rewrite to_arrK.
  - by move=> s HCMP; rewrite (truncate_word_le _ HCMP).
Qed.

Lemma truncate_val_noerrty t v :
  subctype t (type_of_val v) ->
  truncate_val t v <> Error ErrType.
Proof.
  rewrite /truncate_val. move=> Hsub.
  apply: rbind_noerrty => //; by apply of_val_noerrty.
Qed.

Lemma mapM2_truncate_val_type tys vs vs' :
  mapM2 ErrType truncate_val tys vs = ok vs' ->
  List.Forall2 (fun cty v => type_of_val v = cty) tys vs'.
Proof.
  elim: tys vs vs' => [|t ts IH] [|v vs] vs' //=.
  - by move=> [<-].
  - t_xrbindP=> v' /truncate_val_has_type Htyv vs'' /IH Hmap <-.
    by apply: List.Forall2_cons.
Qed.

Lemma compat_val_defined ty v :
  is_defined v ->
  compat_val ty v = (type_of_val v == ty).
Proof. by rewrite /compat_val => ->. Qed.

(* A well-typed expression makes progress in either mode: the program reads its
   expressions in its mode, the assertions in the total mode. *)
Section MODE.

Context {sm : SemMode}.

Lemma read_noerrty {ptr : eqType} {P : pointer_op ptr} {cm : Type} {CM : coreMem ptr cm}
    (m : cm) al p ws :
  read m al p ws <> Error ErrType.
Proof.
  rewrite /read /assert.
  case: ifP => _ //.
  apply rbind_noerrty => [//| _ _].
  apply rbind_noerrty => [|//].
  apply: mapM_noerrty => k _ h; exact: (get_noerrty h).
Qed.

Lemma write_noerrty {ptr : eqType} {P : pointer_op ptr} {cm : Type} {CM : coreMem ptr cm}
  (m : cm) al ptr' sz (w : word sz):
  write m al ptr' w <> Error ErrType.
Proof.
  rewrite /write /assert.
  case: ifP => _ //.
  apply: foldM_noerrty => a b h; exact: (set_noerrty h).
Qed.

Lemma sem_sop1_typed_noerrty op (x : sem_t (eval_atype (type_of_op1 op).1)) :
  sem_sop1_typed op x <> Error ErrType.
Proof.
  case: op x => [ | | | | | | [] | ? [?|?|?|?|?|?]] x //=;
  rewrite /sem_sop1_typed /mk_sem_op /check_safe => /=; by case: ifP.
Qed.

Lemma sem_sop1_noerrty op v :
  subctype (eval_atype (type_of_op1 op).1) (type_of_val v) ->
  sem_sop1 op v <> Error ErrType.
Proof.
  move=> Hsub; rewrite /sem_sop1.
  apply: rbind_noerrty => [|x _]; first exact: of_val_noerrty Hsub.
  apply: rbind_noerrty => [|_ _ //].
  exact: sem_sop1_typed_noerrty.
Qed.

Lemma sem_sop2_typed_noerrty op
    (x1 : sem_t (eval_atype (type_of_op2 op).1.1))
    (x2 : sem_t (eval_atype (type_of_op2 op).1.2)) :
  sem_sop2_typed op x1 x2 <> Error ErrType.
Proof.
  case: op x1 x2 =>
    [ (* Obeq Oand Oor *)           | |
    | (* Oadd Omul Osub *)          [] | [] | []
    | (* Odiv Omod Omin Omax*)      ? [|?] | ? [|?] | ? [|?] | ? [|?]
    | (* Oland Olor Olxor Olsr *)   | | |
    | (* Olsl Oasr *)               [] | []
    | (* Oror Orol *)               |
    | (* Oeq Oneq *)                [] | []
    | (* Olt Ole Ogt Oge *)         [] | [] | [] | []
    | (* Ovadd..Ovasr *)            | | | | |
    | (* Owi2 *)                    ?? [] ] x1 x2 //=;
  rewrite /sem_sop2_typed /mk_sem_op /check_safe => /=; by case: ifP.
Qed.

Lemma sem_sop2_noerrty op v1 v2 :
  subctype (eval_atype (type_of_op2 op).1.1) (type_of_val v1) ->
  subctype (eval_atype (type_of_op2 op).1.2) (type_of_val v2) ->
  sem_sop2 op v1 v2 <> Error ErrType.
Proof.
  move=> hsub1 hsub2; rewrite /sem_sop2.
  apply: rbind_noerrty => [|x1 _]; first exact: of_val_noerrty hsub1.
  apply: rbind_noerrty => [|x2 _]; first exact: of_val_noerrty hsub2.
  apply rbind_noerrty => [|_ _ //].
  exact: sem_sop2_typed_noerrty.
Qed.

Lemma app_sopn_noerrty T ts (f : sem_prod ts (exec T)) vs :
  sem_forall (fun r => r <> Error ErrType) ts f ->
  List.Forall2 (fun t v => subctype t (type_of_val v)) ts vs ->
  app_sopn ts f vs <> Error ErrType.
Proof.
  move=> Hsemf HF.
  elim: HF f Hsemf => [| cty v ts' vs' Hsub HF' IH] f Hsemf //=.
  apply rbind_noerrty => [| t Hofv]; first by apply of_val_noerrty.
  by apply/IH.
Qed.

Lemma on_arr_var_noerrty {T} vm x ws n (f : forall len, WArray.array len -> exec T) :
  ty_var x = aarr ws n ->
  (forall (t : WArray.array (arr_size ws n)), f _ t <> Error ErrType) ->
  on_arr_var (get_var vm x) f <> Error ErrType.
Proof.
  rewrite /ty_var /get_gvar /get_var /assert => /= Htyx Hf.
  move: (Vm.getP (sm := sm) vm (v_var x)).
  rewrite Htyx /assert => /compat_valEl [t ->].
  apply: rbind_noerrty => [|v]; first by apply: rbind_noerrty.
  t_xrbindP => _ <- //.
Qed.

Lemma on_arr_gvar_noerrty {T} vm x ws n (f : forall len, WArray.array len -> exec T) :
  (forall g, List.In g gd -> check_global_decl g = ok tt) ->
  check_var x = ok tt ->
  ty_gvar x = aarr ws n ->
  (forall (t : WArray.array (arr_size ws n)), f _ t <> Error ErrType) ->
  on_arr_var (get_gvar gd vm x) f <> Error ErrType.
Proof.
  move=> Hgd /check_varP Hx Htyx Hf; rewrite /get_gvar; case: ifP => Hlv.
  - exact: on_arr_var_noerrty Htyx Hf.
  have [ga E] := Hx Hlv.
  rewrite /get_global /get_global_value E /=.
  have Hp := check_global_declP (Hgd _ (assoc_mem' E)).
  move: Hp; rewrite /ty_gvar /ty_var in Htyx; rewrite Htyx => /= Hp.
  rewrite Hp eqxx /=.
  by move: Hp => /type_of_valI [a ->]; exact: Hf.
Qed.

Lemma mk_semi_aux_noerrty {T T'} (Pf : values -> T -> exec T') e vs tin f :
  (forall vs t, Pf vs t <> Error e) ->
  sem_forall (fun r => r <> Error e) tin (mk_semi_aux Pf vs tin f).
Proof.
  move=> HPf.
  elim: tin vs f => [vs f | ty tys IH vs f] /=; first exact: HPf.
  move=> v. exact: IH.
Qed.

Lemma semi_noerrty instr_d :
  sem_forall (fun r => r <> Error ErrType) (map eval_atype (tin instr_d)) (semi instr_d).
Proof.
  have [_ _ _ Hi_err] := and4P (i_wf instr_d).
  rewrite /semi/mk_semi.
  apply: mk_semi_aux_noerrty => vs t.
  apply: rbind_noerrty => //.
  rewrite /check_safe.
  case: ifP => // _.
  by case: (i_err instr_d) Hi_err.
Qed.

(* Expr Preservation *)

Lemma ty_expr_preserves (s : estate) e ty v :
  ty_expr e = ok ty ->
  sem_pexpr gd s e = ok v ->
  type_of_val v = eval_atype ty.
Proof.
  case: e =>
    [ z
    | b
    | ws n
    | x
    | al aa sz x e
    | al aa sz x e
    | al sz e
    | op e
    | op e1 e2
    | op es
    | t e e1 e2
    ] /=.
  1-3: by move=> [<-] [<-].
  2-3: by rewrite /ty_get_set /ty_get_set_ /ty_get_set_sub /ty_get_set_sub_; t_xrbindP=> _ _ _ _ _ <-;
       rewrite /on_arr_var; t_xrbindP=> -[] // len a; t_xrbindP=> _ _ _ _ _ ? _ <-.
  - t_xrbindP => _. by move=> <- /get_gvar_compat [] /= /compat_val_defined -> /eqP.
  - by rewrite /ty_load_store /ty_load_store_; t_xrbindP=> _ _ _ <- _ _ _ _ ? _ <-.
  - rewrite /= /type_of_op1 /sem_sop1.
    by case: op => [ | | | | | | [] | ? []] //=; t_xrbindP => *; subst.
  - rewrite /= /sem_sop2 /type_of_op2.
    by case: op =>
      [ | | | [] | [] | [] | ? [] | ? [] | ? [] | ? [] | | | | | [] | [] | | | [] | [] | | |
      | | | | | | | | ?? [] ] //=; t_xrbindP => *; subst.
  - rewrite /= /sem_opN /type_of_opN.
    by case: op => //=; t_xrbindP => *; subst.
  - rewrite /= /check_expr /check_expr_.
    t_xrbindP=> ? _ _ ? _ _ ? _ _ <- b ? _ _ ? ? _
      /truncate_val_has_type hv1 ? ? _ /truncate_val_has_type hv2 <-.
    by case: b.
Qed.

Lemma ty_exprs_preserves es tes vs s:
  mapM ty_expr es = ok tes ->
  sem_pexprs gd s es = ok vs ->
  List.Forall2 (fun te v => type_of_val v = eval_atype te) tes vs.
Proof.
  move => /mapM_Forall2 Htes /mapM_Forall2 Hsems.
  apply: (Forall2_trans _ (Forall2_flip Htes) Hsems) => e te v Hte Hsem.
  exact: ty_expr_preserves Hte Hsem.
Qed.

(* Expr Progress *)
Lemma check_exprs_subctype s es tins vs :
  check_exprs es tins = ok tt ->
  mapM (sem_pexpr gd s) es = ok vs ->
  List.Forall2 (fun t v => subctype t (type_of_val v)) (map eval_atype tins) vs.
Proof.
  rewrite /check_exprs /check_exprs_.
  set err := E.arity_mismatch _ _. clearbody err.
  elim: es tins vs => [|e es IH] [|tin tins'] vs //=.
  - by move=> _ [<-].
  - rewrite /check_expr /check_expr_. t_xrbindP => tye Htye /check_typeP Hsub Hc v Hs vs' Hmap <-.
    apply List.Forall2_cons; last apply (IH _ _ Hc Hmap).
    rewrite (ty_expr_preserves Htye Hs).
    apply (subatype_subctype Hsub).
Qed.

Lemma sem_to_int_noerrty s e tye :
  ty_expr e = ok tye ->
  check_int e tye = ok tt ->
  sem_pexpr gd s e <> Error ErrType ->
  (Let x := sem_pexpr gd s e in to_int x) <> Error ErrType.
Proof.
  move=> Hty /check_typeP/eqP Htyeint Hne.
  apply: rbind_noerrty => // v /(ty_expr_preserves Hty) Htv.
  by apply: (of_val_noerrty (t := cint)); rewrite Htv -Htyeint.
Qed.

Lemma sem_to_bool_noerrty s e tye err :
  ty_expr e = ok tye ->
  check_type err tye abool = ok tt ->
  sem_pexpr gd s e <> Error ErrType ->
  (Let x := sem_pexpr gd s e in to_bool x) <> Error ErrType.
Proof.
  move=> Hty /check_typeP/eqP Htyebool Hne.
  apply: rbind_noerrty => // v /(ty_expr_preserves Hty) Htv.
  by apply: (of_val_noerrty (t := cbool)); rewrite Htv -Htyebool.
Qed.

Lemma sem_to_pointer_noerrty s e tye err :
  ty_expr e = ok tye ->
  check_type err tye (aword Uptr) = ok tt ->
  sem_pexpr gd s e <> Error ErrType ->
  (Let x := sem_pexpr gd s e in to_pointer x) <> Error ErrType.
Proof.
  move=> Htye /check_typeP/subatype_subctype Hsub Hsem.
  apply: rbind_noerrty => // v /(ty_expr_preserves Htye) Htv.
  by apply: (of_val_noerrty (t := (cword Uptr))); rewrite Htv Hsub.
Qed.

Lemma sem_truncate_val_noerrty s e ty t err :
  sem_pexpr gd s e <> Error ErrType ->
  ty_expr e = ok ty ->
  check_type err ty t = ok tt ->
  (Let v := sem_pexpr gd s e in truncate_val (eval_atype t) v) <>
    Error ErrType.
Proof.
  move=> Hsem Hty /check_typeP Hsub.
  apply rbind_noerrty => [//| v /(ty_expr_preserves Hty) Hvty].
  apply/truncate_val_noerrty. rewrite Hvty. by apply subatype_subctype.
Qed.

Lemma ty_expr_progress (s : estate) (e : pexpr) (ty : atype) :
  allM check_global_decl gd = ok tt ->
  ty_expr e = ok ty ->
  sem_pexpr gd s e <> Error ErrType.
Proof.
  move=> /allMP Hgd.
  elim: e ty =>
    [ | | | x | ??? x e IH | ??? x e IH | ? ws e IH
    | op e IHe | op e1 IHe1 e2 IHe2 | op es H | t e1 IHe1 e2 IHe2 e3 IHe3 ] ty //=.
  - t_xrbindP => /check_varP Hx _ /=.
    rewrite /get_gvar /get_var /get_global /get_global_value.
    case Hlv: (is_lvar x).
    - by case: (is_defined (evm s).[gv x]).
    have [ga E] := Hx Hlv.
    by rewrite E /=; move: (check_global_declP (Hgd _ (assoc_mem' E))) => /= /eqP ->.
  - rewrite /ty_get_set /ty_get_set_.
    t_xrbindP => Hx tye Htye /check_arrayP [ws [n Htyx]] HtyeInt _.
    apply (on_arr_gvar_noerrty Hgd Hx Htyx) => t'.
    apply: rbind_noerrty => [|i _]; first exact: sem_to_int_noerrty Htye HtyeInt (IH _ Htye).
    apply: rbind_noerrty => [| _ _ //].
    exact: read_noerrty.
  - rewrite /ty_get_set_sub /ty_get_set_sub_.
    t_xrbindP => Hx tye Htye /check_arrayP [ws [n Htyx]] HtyeInt _.
    apply (on_arr_gvar_noerrty Hgd Hx Htyx) => t'.
    apply: rbind_noerrty => [|i _]; first exact: sem_to_int_noerrty Htye HtyeInt (IH _ Htye).
    apply: rbind_noerrty => [| _ _ //].
    rewrite /WArray.get_sub.
    case: ifP => _ //.
  - rewrite /ty_load_store /ty_load_store_.
    t_xrbindP => tye Htye /check_ptrP [ws' Htyeword ?] _.
    apply: rbind_noerrty => [|w2 _].
    - apply: rbind_noerrty => [|v /(ty_expr_preserves Htye) Htv]; first exact: IH Htye.
      by apply: (of_val_noerrty (t := cword Uptr)); rewrite Htv Htyeword.
    apply: rbind_noerrty => [|_ _ //]; exact: read_noerrty.
  - rewrite /check_expr /check_expr_.
    case htop: (type_of_op1 op) => [tin tout].
    t_xrbindP => te hte /check_typeP hsub _.
    apply rbind_noerrty => [|v Hs]; first exact: IHe hte.
    apply sem_sop1_noerrty.
    rewrite htop /= (ty_expr_preserves hte Hs). apply: subatype_subctype hsub.
  - rewrite /check_expr /check_expr_.
    case htop: (type_of_op2 op) => [[tin1 tin2] tout].
    t_xrbindP => te1 hte1 /check_typeP hsub1 te2 hte2 /check_typeP hsub2 _.
    move: (IHe1 _ hte1) (IHe2 _ hte2) => Hs1 Hs2.
    apply: rbind_noerrty => //= v1 he1.
    apply: rbind_noerrty => //= v2 he2.
    apply sem_sop2_noerrty.
    - rewrite htop /= (ty_expr_preserves hte1 he1). apply (subatype_subctype hsub1).
    - rewrite htop /= (ty_expr_preserves hte2 he2). apply (subatype_subctype hsub2).
  - case htop: (type_of_opN op) => [tins touts].
    t_xrbindP => Hc _.
    apply: rbind_noerrty => [|vs Hmap].
    - apply mapM_noerrty => e HIn.
      have [tin _ Htyok] := fold2_In Hc HIn.
      move: Htyok. rewrite /check_expr /check_expr_. t_xrbindP => te hte _.
      apply (H e HIn te hte).
    - clear H Hgd.
      rewrite /sem_opN.
      apply rbind_noerrty => [/=|//].
      apply app_sopn_noerrty; first by apply/sem_forall_m/sem_opN_typed_ok => -[].
      - rewrite htop /=.
        exact: check_exprs_subctype Hc Hmap.
  - rewrite /check_expr /check_expr_.
    t_xrbindP => ty1 Hty1 /check_typeP/eqP Hbool ty2 Hty2 Hc2 ty3 Hty3 Hc3 _.
    apply rbind_noerrty => [|b _].
    - apply rbind_noerrty => [//|v1 /(ty_expr_preserves Hty1)]; first exact: IHe1 Hty1.
      rewrite -Hbool /=. case v1 => [ | | | | []] //.
    - apply rbind_noerrty => [|? _]; first by exact: sem_truncate_val_noerrty (IHe2 _ Hty2) Hty2 Hc2.
      apply rbind_noerrty => [|//].
      exact: sem_truncate_val_noerrty (IHe3 _ Hty3) Hty3 Hc3.
Qed.

Lemma ty_exprs_progress es tes s:
  allM check_global_decl gd = ok tt ->
  mapM ty_expr es = ok tes ->
  sem_pexprs gd s es <> Error ErrType.
Proof.
  move=> Hgd Hes.
  rewrite /sem_pexprs.
  apply: mapM_noerrty => e HIn.
  have [te [_ Htye]] := (mapM_In Hes HIn).
  apply: (ty_expr_progress Hgd Htye) => //.
Qed.

Lemma check_exprs_progress es tys s:
  allM check_global_decl gd = ok tt ->
  check_exprs es tys = ok tt ->
  sem_pexprs gd s es <> Error ErrType.
Proof.
  move=> Hgd Hes.
  rewrite /sem_pexprs. apply: mapM_noerrty => e HIn.
  rewrite /check_exprs /check_exprs_ /check_expr /check_expr_ in Hes.
  have [ty Hty]:= (fold2_In Hes HIn).
  t_xrbindP => tye Htye /check_typeP /subatype_subctype Hsub /=.
  apply: (ty_expr_progress Hgd Htye) => //.
Qed.

(* Lvalues: progress *)

End MODE.

Lemma write_var_noerrty (x : var_i) v s :
  subctype (eval_atype (vtype x)) (type_of_val v) ->
  write_var x v s <> Error ErrType.
Proof.
  rewrite /write_var /set_var /assert => /(subctype_truncatable true) ->.
  by case: ifP.
Qed.

Lemma write_lval_progress x v s ty :
  allM check_global_decl gd = ok tt ->
  type_of_val v = eval_atype ty ->
  check_lval x ty = ok tt ->
  write_lval gd x v s <> Error ErrType.
Proof.
  move=> Hgd Hvty. rewrite /check_lval /ty_lval /=.
  case: x => [?? | ? | ???? | ????? | ?????] //=.
  - rewrite /write_none /assert => /check_typeP/subatype_subctype.
    by rewrite -Hvty => /(subctype_truncatable true) ->; case: ifP.
  - move=> /check_typeP/subatype_subctype; rewrite -Hvty.
    exact: write_var_noerrty.
  - rewrite /ty_load_store /ty_load_store_.
    t_xrbindP => _ tye Htye /check_ptrP [???] <- /check_typeP/subatype_subctype.
    rewrite -Hvty => Hsubc; subst tye.
    apply: rbind_noerrty => [|?].
    + apply: rbind_noerrty => [/(ty_expr_progress Hgd Htye) //| ? Hsem].
      apply: (of_val_noerrty (t := cword Uptr)).
      by rewrite (ty_expr_preserves Htye Hsem).
    t_xrbindP => ve Hsem Htoptr.
    apply: rbind_noerrty => [/(of_val_noerrty Hsubc) //| ??].
    by apply: rbind_noerrty => [|//]; exact: write_noerrty.
  - rewrite /ty_get_set /ty_get_set_.
    t_xrbindP => ? _ ? Hty2 /check_arrayP [ws' [n Htyarr]] Hcint <- /check_typeP/subatype_subctype.
    rewrite -Hvty => Hsubc /=.
    apply: (on_arr_var_noerrty Htyarr) => t.
    apply: rbind_noerrty => [|??].
    + by apply: (sem_to_int_noerrty Hty2 Hcint); apply: (ty_expr_progress Hgd Hty2).
    apply: rbind_noerrty => [|??]; first exact: of_val_noerrty Hsubc.
    apply: rbind_noerrty => [|t0 _]; first by rewrite /WArray.set; exact: write_noerrty.
    apply: write_var_noerrty.
    apply: (ty_gvarP Htyarr).
  - rewrite /ty_get_set_sub /ty_get_set_sub_.
    t_xrbindP => ? _ ? Hty2 /check_arrayP [ws' [n Htyarr]] Hcint <- /check_typeP/subatype_subctype.
    rewrite -Hvty => Hsubc /=.
    apply: (on_arr_var_noerrty Htyarr) => t.
    apply: rbind_noerrty => [|??].
    + by apply: (sem_to_int_noerrty Hty2 Hcint); apply: (ty_expr_progress Hgd Hty2).
    apply: rbind_noerrty => [|??]; first exact: of_val_noerrty Hsubc.
    apply: rbind_noerrty => [|t0 _]; first by rewrite /WArray.set_sub; case: ifP.
    apply: write_var_noerrty.
    apply: (ty_gvarP Htyarr).
Qed.

Lemma write_lvals_progress tout xs vs s:
  allM check_global_decl gd = ok tt ->
  List.Forall2 (fun (x : lval) (ty : atype) => check_lval x ty = ok tt) xs tout ->
  List.Forall2 (fun (aty : atype) (v : value) => type_of_val v = eval_atype aty) tout vs ->
  write_lvals gd s xs vs <> Error ErrType.
Proof.
  move => Hgd Hxs Hvs.
  rewrite /write_lvals.
  apply: (fold2_noerrty (R := fun x v => forall s, write_lval gd x v s <> Error ErrType)) => //.
  apply: (Forall2_trans _ Hxs Hvs) => ty x v Hx Hty s0.
  apply: (write_lval_progress Hgd Hty Hx).
Qed.

Lemma check_eassertP a s :
  allM check_global_decl gd = ok tt ->
  check_eassert a = ok tt ->
  sem_eassert gd s a <> Error ErrType.
Proof.
  move => Hgd.
  elim: a => [e | o es | | e1 e2 | a1 IH1 a2 IH2] => //=.
  - rewrite /check_expr /check_expr_. t_xrbindP => tye Htye Hchk.
    apply: sem_to_bool_noerrty Htye Hchk (ty_expr_progress Hgd Htye).
  - move=> Hchkes.
    apply rbind_noerrty => [|vs HmapM].
    - apply mapM_noerrty => e HIn.
      have [tin _ Htyok] := fold2_In Hchkes HIn.
      move: Htyok. rewrite /check_expr /check_expr_. t_xrbindP => te Hte _.
      apply: (ty_expr_progress Hgd Hte).
    - apply: app_sopn_noerrty; first by apply/sem_forall_m/sem_opN_safety_typed_ok => -[].
      exact: (check_exprs_subctype Hchkes HmapM).
  - rewrite /check_expr /check_expr_. t_xrbindP => te1 Hte1 Hce1 te2 Hte2 Hce2.
    apply: rbind_noerrty => [| w ]; first apply: sem_to_pointer_noerrty Hte1 Hce1 (ty_expr_progress Hgd Hte1).
    t_xrbindP => v1 Hsem1 Hto_pointer1.
    apply: rbind_noerrty => //; apply: sem_to_int_noerrty Hte2 Hce2 (ty_expr_progress Hgd Hte2).
  - t_xrbindP => /IH1 Hchk1 /IH2 Hchk2.
    apply: rbind_noerrty => [//| b Hsem].
    apply: rbind_noerrty => //.
Qed.


(* ------------------------------------------------------------------------- *)
(* The declassify event                                                       *)

(* Turning a value into a declassified one only reads memory. *)
Lemma declassify_val_of_value_noerrty v :
  declassify_val_of_value v <> Error ErrType.
Proof.
case: v => //= len a.
apply: rbind_noerrty => [|_ _] //.
apply: mapM_noerrty => *; exact: (read_noerrty (sm := partial)).
Qed.

Lemma read_bytes_noerrty (m : mem) p len :
  read_bytes m p len <> Error ErrType.
Proof.
apply: mapM_noerrty => *; rewrite /read8; exact: (read_noerrty (sm := partial)).
Qed.

(* A declassify takes one argument; the event truncates it to the declassified
   type, or reads the bytes it points to. *)
Lemma event_of_opn_noerrty o d (m : mem) vs :
  is_Odeclassify o = Some d ->
  List.Forall2 (fun aty v => subctype (eval_atype aty) (type_of_val v)) (sopn_tin o) vs ->
  event_of_opn d m vs <> Error ErrType.
Proof.
case: is_OdeclassifyP => [[ty|len] [<-]|//] /=; rewrite /sopn_tin /=;
  move=> /List_Forall2_inv_l [v [vs' [-> [hsub _]]]] /=.
+ apply: rbind_noerrty => [|_ _]; first by rewrite /assert; case: ifP.
  apply: rbind_noerrty => [|v' _]; first exact: truncate_val_noerrty hsub.
  by apply: rbind_noerrty => [|? _] //; exact: declassify_val_of_value_noerrty.
apply: rbind_noerrty => [|p _]; first exact: of_val_noerrty hsub.
by apply: rbind_noerrty => [|? _] //; exact: read_bytes_noerrty.
Qed.

End GLOBALS.


Section PROG.

Context
  {E E0 : Type -> Type}
  {wE : with_Error E E0}
  {sD : Declassify_subevent E0}
  {p  : prog}
  {ev : extra_val_t}
  {iE0 : InvEvent E0}.

Notation check_var      := (check_var (p_globs p)).
Notation ty_expr        := (ty_expr (p_globs p)).
Notation check_expr     := (check_expr (p_globs p)).
Notation check_exprs    := (check_exprs (p_globs p)).
Notation ty_get_set     := (ty_get_set (p_globs p)).
Notation ty_get_set_sub := (ty_get_set_sub (p_globs p)).
Notation ty_load_store  := (ty_load_store (p_globs p)).
Notation ty_lval        := (ty_lval (p_globs p)).
Notation check_lval     := (check_lval (p_globs p)).
Notation check_lvals    := (check_lvals (p_globs p)).
Notation check_eassert  := (check_eassert (p_globs p)).
Notation check_instr    := (check_instr (p_globs p)).
Notation check_contract := (check_contract (p_globs p)).
Notation check_fun      := (check_fun (p_globs p)).

Definition noerrty err : Prop :=
  err <> ErrType.

#[local] Instance typing_invErr : InvErr :=
  {| invErr_ := noerrty |}.

(* The typing judgement bounds the errors a program raises; it says nothing
   about the values it declassifies, hence the invariant is assumed to hold of
   every declassify event. *)
Hypothesis preInv_decl : forall e : DeclassifyEvent unit, preInvDeclassify e.

Lemma rhoare_noerrty {I O} (P : Pred I) (F : fresult error I O) (Q : Pred O) :
  (forall i, P i -> F i <> Error ErrType) ->
  (forall i o, P i -> F i = ok o -> Q o) ->
  rhoare P F Q noerrty.
Proof.
  move=> Herr HQ. rewrite /rhoare /rhoare_io => i HP.
  case HF: (F i) => [o|err].
  - exact: (HQ i o HP HF).
  - move => ?. subst err. by apply (Herr i HP).
Qed.

#[local] Instance spec : HoareSpec :=
  {|
    preF_ := fun fn fs =>
            (exists fd, get_fun (p_funcs p) fn = ok fd /\
              List.Forall2 (fun t v => subctype t (type_of_val v))
                                      (map eval_atype (f_tyin fd)) (fvals fs));
    postF_ := fun fn fs fs' =>
            (exists fd, get_fun (p_funcs p) fn = ok fd /\
              List.Forall2 (fun t v => t == (type_of_val v))
                                      (map eval_atype (f_tyout fd)) (fvals fs'));
  |}.

Lemma preF_tyin fn fd fs :
  preF fn fs ->
  get_fun (p_funcs p) fn = ok fd ->
  List.Forall2 (fun t v => subctype t (type_of_val v))
               (map eval_atype (f_tyin fd)) (fvals fs).
Proof.
  move=> [fd0 [Hget_fun0 HF] Hget_fun].
  move: Hget_fun0. by rewrite Hget_fun => -[->].
Qed.

Lemma postF_tyout fn fd fs fs' :
  postF fn fs fs' ->
  get_fun (p_funcs p) fn = ok fd ->
  List.Forall2 (fun (t : ctype) v => t == (type_of_val v))
               (map eval_atype (f_tyout fd)) (fvals fs').
Proof.
  move=> [fd0 [Hget_fun0 HF] Hget_fun].
  move: Hget_fun0. by rewrite Hget_fun => -[->].
Qed.

Section CMD.
Context {Ec E0c : Type -> Type}
        {wEc : with_Error Ec E0c}
        {sDc : Declassify_subevent E0c}
        {iE0c : InvEvent E0c}
        {sem_Fc : sem_Fun Ec}.

Context (Hgd: allM check_global_decl (p_globs p) = ok tt)
        (Hfns: allM (check_fun (p_funcs p)) (rev (p_funcs p)) = ok tt)
        (Hdecl: forall e : DeclassifyEvent unit,
           preInvDeclassify (wE := wEc) (sD := sDc) (iE0 := iE0c) e).

Let Pc (c:cmd) :=
  (check_cmd check_instr (p_funcs p) c) = ok tt ->
  hoare p ev PredT c PredT.
Let Pi (i: instr) :=
  Pc [::i].
Let Pi_r (i: instr_r) :=
  forall ii, Pi (MkI ii i).

Lemma check_cmdP:
  (forall ii fn, hoare_f_ii p ev preF ii fn postF) ->
  (forall c, (check_cmd check_instr (p_funcs p) c) = ok tt ->
  hoare p ev PredT c PredT).
Proof using Hgd Hfns Hdecl.
  move=> Hhoare_f_ii c.
  rewrite /check_cmd /allM.
  apply (cmd_rect (Pr := Pi_r) (Pi:=Pi) (Pc:=Pc)) => //; subst Pi_r Pi Pc => /=.
  by move=> ? ; apply hoare_skip.
  move=> /= i c0 Hi Hc  Hcheck .
  move: Hcheck. rewrite /check_cmd /allM. rewrite -cat1s. rewrite foldM_cat. t_xrbindP=>*.
  apply hoare_cons with (R:=PredT) => //=; first by apply Hi => //=.
  by apply Hc.
  - (*Cassgn*)
    move => x a ty e ? //=.
    rewrite  /check_cmd /allM  /= /check_expr /check_expr_ => /=.
    t_xrbindP => tye Htye /check_typeP /subatype_subctype Hsub Htyx _.
    apply hoare_assgn with (Rv:=fun v=>(type_of_val v = eval_atype tye)) (Rtr:=fun v=> (type_of_val v = eval_atype ty)) (Qerr:=noerrty) => [//| |s _ | v Hvty ].
    - apply: rhoare_noerrty => [s _ | s v _ Hsem ].
      - by apply: ty_expr_progress Hgd Htye.
      exact: (ty_expr_preserves Htye Hsem).
    - apply: rhoare_noerrty => [v Hvtye | v v' _ Hvv'].
      + apply: truncate_val_noerrty. by rewrite Hvtye.
      + apply: (truncate_val_has_type Hvv').
    - apply: rhoare_noerrty => [s _ | //].
      apply: (write_lval_progress Hgd Hvty Htyx).
  - (*Copn*)
    move => xs ? o es ?.
    rewrite /check_cmd /allM /=.
    unfold sopn_tin.
    t_xrbindP => /check_exprsP [tes Htes Htin] /check_lvalsP Hxs.
    rewrite /sopn_i_valid.
    case: ifP => // Hvalid _ _.
    apply hoare_opn with (Rve:=List.Forall2 (fun aty v => (type_of_val v = eval_atype aty)) tes) (Rvo:=List.Forall2 (fun aty v => (type_of_val v = eval_atype aty)) (sopn_tout o)) (Qerr:=noerrty) => //.
    - apply rhoare_noerrty => [s _ | s vs _ Hsem]; first exact: (ty_exprs_progress Hgd Htes).
      exact: (ty_exprs_preserves Htes Hsem).
    - case hd: (is_Odeclassify o) => [d|//] vs Hvs.
      have Htinvs : List.Forall2 (fun aty v => subctype (eval_atype aty) (type_of_val v))
                      (tin (get_instr_desc o)) vs.
      - by apply: (Forall2_trans _ Htin Hvs) => t t' v /subatype_subctype Hsub ->.
      apply: rhoare_noerrty => [s _ | s e _ _];
        first exact: event_of_opn_noerrty hd Htinvs.
      exact: Hdecl.
    - move => s _. apply: rhoare_noerrty => [vs Hvs | vs vs' Hvs].
      - rewrite /exec_sopn. apply: rbind_noerrty => [|sem_o];
        first by rewrite /sopn_sem /assert Hvalid.
        rewrite /sopn_sem/sopn_sem_. t_xrbindP => _ <-.
        apply: rbind_noerrty => //.
        apply: app_sopn_noerrty; first exact: semi_noerrty.
        have Htinvs : List.Forall2 (fun aty v => subctype (eval_atype aty) (type_of_val v))
                        (tin (get_instr_desc o)) vs.
        - by apply: (Forall2_trans _ Htin Hvs) => t t' v /subatype_subctype Hsub ->.
        - have Hmap := Forall2_flip (map_Forall2 eval_atype (tin (get_instr_desc o))).
          apply: (Forall2_trans _ (Hmap _ _) Htinvs) => aty cty v -> //.
      - move=> /sopn_toutP Hty.
        have Hvs' : List.Forall2 (fun cty v => type_of_val v = cty) (map eval_atype (sopn_tout o)) vs'.
        - rewrite -Hty. exact: (Forall2_flip (map_Forall2 type_of_val vs')).
        - have Heval := map_Forall2 eval_atype (sopn_tout o).
          apply: (Forall2_trans _ (Heval _ _) Hvs') => cty aty v -> //.
    - move=> vs Hvs.
      apply: rhoare_noerrty => // s _ .
      exact: (write_lvals_progress Hgd Hxs Hvs).
  - (*Csyscall*)
    move => xs o es ii.
    rewrite /check_cmd /allM /=.
    t_xrbindP => /check_exprsP [tes Htes Htin] /check_lvalsP Htout _.
    apply hoare_syscall with (Rv:=List.Forall2 (fun aty v => (type_of_val v = eval_atype aty)) tes) (Ro:=fun (fs : fstate) => (List.Forall2 (fun aty v => (type_of_val v = eval_atype aty)) (scs_tout (syscall_sig_u o)) (fs.(fvals)))) (Qerr:=noerrty) => //.
    - apply rhoare_noerrty => [s _ | s vs _ Hsem]; first exact: (ty_exprs_progress _ Htes).
      exact: (ty_exprs_preserves Htes Hsem).
    - move => s _. apply: rhoare_noerrty => [vs Hvs | vs s' Hvs].
      - rewrite /fexec_syscall.
        apply: rbind_noerrty => [| [[??] ??]] => //.
        rewrite /exec_syscall/sCP_unit/exec_syscall_u/exec_getrandom_u.
        move: Htin Htout. case: o => /=.
        move => ws len Htin Htout.
        apply: rbind_noerrty => //.
        apply: rbind_noerrty => [| arr Harr].
        - have Hsub : List.Forall2 (fun (t : atype) (v : value) => subctype (eval_atype t) (type_of_val v)) [:: aarr ws len] vs.
          - apply: (Forall2_trans _ Htin Hvs) => t1 t2 v /subatype_subctype ? -> //.
          - move/List_Forall2_inv_l: Hsub => [v [vs' [-> [Hsub /List_Forall2_inv_l ->]]]].
            exact: (of_val_noerrty Hsub).
        - apply: rbind_noerrty => //.

          rewrite /WArray.fill.
          apply: rbind_noerrty => [| ? _].
          - have H1 := get_random_size (escs s) (arr_size ws len).
            by rewrite H1 eqxx.
          - apply: rbind_noerrty => //.
            rewrite /WArray.fill_aux/WArray.set.
            apply: foldM_noerrty => a b.
            apply: rbind_noerrty => //.
            exact: write_noerrty.
      - rewrite /scs_tout/syscall_sig_u.
        case: o Htin Htout => ws len Htin Htout.
        rewrite /fexec_syscall/exec_syscall/sCP_unit/exec_syscall_u/exec_getrandom_u.
        t_xrbindP => _ _ _ _ ? _ <- <- [<-] /=.
        apply (List.Forall2_cons _) => //.
    - rewrite /upd_estate => fs.
      case: o Htin Htout => ws len HF Htin Htout.
      apply: rhoare_noerrty => // s _ .
      exact: (write_lvals_progress Hgd Htin Htout).
  - (*Cassert*)
     move => [al ea] ii.
    rewrite /check_cmd /allM /=.
    t_xrbindP => /(check_eassertP Hgd) Hsem _.
    apply hoare_assert with (Qerr:=noerrty) => //.
    apply: rhoare_noerrty => // s _.
    rewrite /sem_assert.
    apply: rbind_noerrty => [|a _]; first by rewrite /assert_allowed/withassert.
    apply: rbind_noerrty => //= ? _.
    apply: rbind_noerrty => //.
    rewrite /assert. case: ifP => //.
  - (*Cif)*)
    move => e c1 c2 Hc1 Hc2 ?.
    rewrite /check_cmd /allM /= /check_expr /check_expr_. t_xrbindP => tye Htye /check_typeP /= /eqP ?.
    subst tye. move=> /Hc1 Hcheck_c1 /Hc2 Hcheck_c2 _.
    apply: (hoare_if (Qerr:=noerrty)) => //.
    rewrite /sem_cond. apply rhoare_noerrty => [s _ | //].
    apply rbind_noerrty => [|v Hsem]; first exact: ty_expr_progress Hgd Htye.
    apply: (of_val_noerrty (t:=cbool)).
    by rewrite (ty_expr_preserves Htye Hsem).
    by case.
  - (*Cfor*)
    move => i dir lo hi body Hbody ?.
    rewrite /check_cmd /allM /= /check_expr/check_expr_.
    t_xrbindP => tyi Htyi /check_typeP /= /eqP ?; subst tyi.
    move => tylo Htylo /check_typeP /= /eqP ?; subst tylo.
    move => tyhi Htyhi /check_typeP /= /eqP ?; subst tyhi.
    move => /Hbody Hbody_hoare _.
    apply: (hoare_for (Pi:=PredT) (Qerr:=noerrty)) => // [|i'].
    - rewrite /sem_bound. apply: rhoare_noerrty => // s _.
      apply: rbind_noerrty => [|? _].
      - apply: (sem_to_int_noerrty Htylo _ (ty_expr_progress Hgd Htylo)) => //.
      - apply: rbind_noerrty => //.
        apply: (sem_to_int_noerrty Htyhi _ (ty_expr_progress Hgd Htyhi)) => //.
    - apply: rhoare_noerrty => // s _.
      apply: write_var_noerrty => /=.
      move: Htyi. rewrite /ty_expr.
      t_xrbindP => _.
      apply: (ty_gvarP).
  - (*Cwhile*)
    move => al c1 e ? c2 Hc1 Hc2 inf.
    rewrite /check_cmd /allM /= /check_expr /check_expr_. t_xrbindP => tye Htye /check_typeP /= /eqP ?.
    subst tye. move=> /Hc1 Hcheck_c1 /Hc2 Hcheck_c2 _.
    apply: (hoare_while (Qerr:=noerrty)) => //.
    rewrite /sem_cond. apply rhoare_noerrty => [s _ | //].
    apply rbind_noerrty => [|v Hsem]; first exact: ty_expr_progress Hgd Htye.
    apply: (of_val_noerrty (t:=cbool)).
    by rewrite (ty_expr_preserves Htye Hsem).
  - (*Ccall*)
    move=> xs fn es ii.
    rewrite /check_cmd /allM /=. t_xrbindP => f Hgetfun Hes /check_lvalsP Hxs _.
    apply (hoare_call (Qerr:=noerrty) (Pf:=preF) (Qf:=postF)
                      (Rv:=List.Forall2 (fun t v => subctype t (type_of_val v)) (map eval_atype (f_tyin f)))) => //.
    - apply: rhoare_noerrty => [s _ | /= s vs _ Hsem] /=.
      - apply: (check_exprs_progress Hgd Hes).
      - apply: (check_exprs_subctype Hes Hsem).
    - move=> s vs _ Hvs. exists f. by split.
    - move=> vs Hvs. apply rhoare_noerrty => [s _ | ] //.
      rewrite /sem_pre/dc_truncate_val/assert_allowed/withassert => /=.
      move: (allMP (In_rev (get_fun_In Hgetfun)) Hfns).
      rewrite /check_fun/oapp. t_xrbindP => /= Hchk_params Hchk_res Hchk_body Hoapp _.
      move: Hgetfun => /get_funP ->.
      move: Hoapp.
      case Hf_contract: f_contract => [f_contr |] //.
      rewrite /check_contract. t_xrbindP => /check_lvals_vars_subctype Hchk_iparams Hchk_ires Hpre Hpost.
      apply: rbind_noerrty => [|vs' /=]; first exact: (Forall2_mapM2_noerrty Hvs truncate_val_noerrty).
      move=> /mapM2_truncate_val_type Hvs'ty.
      apply: rbind_noerrty => [| s' _].
      - rewrite /write_vars.
        apply: (fold2_noerrty (R:=fun x v => subctype (eval_atype (ty_var x)) (type_of_val v)));
        first by apply: (Forall2_trans _ Hchk_iparams Hvs'ty) => ty x v Hsub ->.
        move=> x v ?. apply: write_var_noerrty.
      - apply: rbind_noerrty => //.
        apply: mapM_noerrty => -[lbl ea] HIn.
        move: (allMP HIn Hpre) => /= Hchk.
        rewrite /sem_assert/assert/assert_allowed/withassert.
        apply rbind_noerrty => // ? _.
        apply rbind_noerrty => [| b _]; first apply: check_eassertP Hgd Hchk.
        apply rbind_noerrty => //; by case: b.
    - move => vs fs fs' Hvs Hfn Hpost_f.
      have Hf_tyout := postF_tyout Hpost_f Hgetfun.
      apply: rhoare_noerrty => // _ _.
      rewrite /sem_post/dc_truncate_val/assert_allowed/withassert => /=.
      move: (allMP (In_rev (get_fun_In Hgetfun)) Hfns).
      rewrite /check_fun/oapp. t_xrbindP => /= Hchk_params Hchk_res Hchk_body Hoapp _.
      move: Hgetfun.
      move => /get_funP ->.
      move: Hoapp.
      case Hf_contract: f_contract => [f_contr |] //.
      rewrite /check_contract. t_xrbindP => /check_lvals_vars_subctype Hchk_iparams /check_lvals_vars_subctype Hchk_ires Hf_pre Hf_post.
      apply: rbind_noerrty => [|vs' /=]; first exact: (Forall2_mapM2_noerrty Hvs truncate_val_noerrty).
      move=> /mapM2_truncate_val_type Hvs'ty.
      rewrite /write_vars.
      apply: rbind_noerrty => [| s' _].
      - apply: (fold2_noerrty (R:=fun x v => subctype (eval_atype (ty_var x)) (type_of_val v)));
        first by apply: (Forall2_trans _ Hchk_iparams Hvs'ty) => ty x v Hsub ->.
        move=> x v ?. apply: write_var_noerrty.
      - apply: rbind_noerrty.
        - apply: (fold2_noerrty (R:=fun x v => subctype (eval_atype (ty_var x)) (type_of_val v)));
          first by apply: (Forall2_trans _ Hchk_ires Hf_tyout) => ty x v Hsub /eqP <-.
          move=> x v ?. apply: write_var_noerrty.
        - move=> s'' Hf. apply: rbind_noerrty => //. apply: mapM_noerrty => -[lbl ea] HIn.
          move: (allMP HIn Hf_post) => /= Hchk.
          rewrite /sem_assert/assert/assert_allowed/withassert.
          apply rbind_noerrty => // ? _.
          apply rbind_noerrty => [| b _]; first apply: check_eassertP Hgd Hchk.
          apply rbind_noerrty => //; by case: b.
    - move => fs fs' HpreF HpostF s _ /=.
      have Hf_tyout := postF_tyout HpostF Hgetfun.
      have Hty : List.Forall2 (fun ty v => type_of_val v = eval_atype ty) (f_tyout f) (fvals fs').
      - apply: (Forall2_trans _ (map_Forall2 eval_atype (f_tyout f)) Hf_tyout).
        by move=> ??? <- /eqP ->.
      case Hupd: (upd_estate _ _ _ _) => //.
      move: Hupd. rewrite /upd_estate/write_lvals.
      move => Hf ?. subst.
      apply: (fold2_noerrty (R := fun x v => forall s, write_lval (p_globs p) x v s <> Error ErrType) _ _ Hf); last by move => *.
      apply: (Forall2_trans _ Hxs Hty) => ty x v Hchk Hv s'.
      exact: (write_lval_progress _ Hv _).
Qed.

End CMD.

Notation fun_safe fn := (khoare_io (preF fn) (isem_fun p ev fn) (postF fn)).

Lemma check_progP:
  check_prog p = ok tt ->
  forall fn, fun_safe fn.
Proof using preInv_decl.
  rewrite /check_prog.
  t_xrbindP=>Hgd Hfns' _.
  have Hfns := check_funsP Hfns'.
  apply: (ihoare_fun_nocontractQerr (Qerr := noerrty)).
  rewrite /hoare_fun_body_hyp.
  move=> fn fs [fd [Hfnp Hargs_ty]]. split; move=> //.
  move: (Hfns _ _ Hfnp).
  move => [/check_lvals_vars_subctype Hf_params Hf_res Hf_body Hf_contract].
  clear Hfns.
  rewrite /sem_pre /sem_post.
  rewrite (get_funP Hfnp).
  split => [e | fs' e [fd' [Hfnp' Hres_ty]] |] => //.
  - rewrite /assert_allowed/withassert /=.
    move: Hf_contract.
    rewrite /oapp.
    case: (f_contract _) => // f_contract.
    rewrite /check_contract.
    t_xrbindP => /check_lvals_vars_subctype Hf_iparams _ /allMP Hf_pre _ HErr He;
    move: HErr; rewrite He.
    rewrite /dc_truncate_val => /=.
    apply rbind_noerrty => [| vs /mapM2_truncate_val_type Hvs].
    - apply (Forall2_mapM2_noerrty Hargs_ty).
      exact: truncate_val_noerrty.
    - apply: rbind_noerrty => [| s _].
      - rewrite /write_vars. apply: (fold2_noerrty _ write_var_noerrty).
        apply: (Forall2_trans _ Hf_iparams Hvs) => ???? -> //.
      - apply rbind_noerrty => //.
        apply: mapM_noerrty => -[lbl ea] Hin.
        have Hcheckpre := (Hf_pre _ Hin).
        rewrite /sem_assert /assert /=.
        apply rbind_noerrty => [| b Hsem] //=; first by apply check_eassertP.
        apply: rbind_noerrty => //.
        case: ifP => //.
  - move: Hres_ty.
    move : (get_fun_eq Hfnp Hfnp') => <- Hres_ty.
    rewrite /assert_allowed/withassert /=.
    move: Hf_contract.
    rewrite /oapp.
    case: (f_contract _) => // f_contract.
    rewrite /check_contract.
    t_xrbindP => /check_lvals_vars_subctype Hf_iparams /check_lvals_vars_subctype Hf_ires /allMP Hf_pre /allMP Hf_post HErr He;
    move: HErr; rewrite He.
    rewrite /dc_truncate_val => /=.
    apply rbind_noerrty => [| vs /mapM2_truncate_val_type Hvs].
    - apply (Forall2_mapM2_noerrty Hargs_ty).
      exact: truncate_val_noerrty.
    - rewrite /write_vars.
      apply: rbind_noerrty => [|s _].
      - apply: (fold2_noerrty _ write_var_noerrty).
        apply: (Forall2_trans _ Hf_iparams Hvs) => ???? -> //.
      - apply rbind_noerrty => [|s' _].
        - apply: (fold2_noerrty _ write_var_noerrty).
          by apply: (Forall2_trans _ Hf_ires Hres_ty) => ??? ? /eqP <-.
        - apply: rbind_noerrty => //.
          apply: mapM_noerrty => -[lbl ea] Hin.
          have Hcheckpost := (Hf_post _ Hin).
          rewrite /sem_assert /assert /=.
          apply rbind_noerrty => [| b Hsem] //=; first by apply check_eassertP.
          apply: rbind_noerrty => //.
          by case: ifP.
  - exists PredT , PredT.
    split => //.
    - rewrite /initialize_funcall.
      apply: rhoare_noerrty=> // fs0 /preF_tyin /(_ Hfnp) Hf_tyin.
      rewrite /dc_truncate_val /=.
      apply: rbind_noerrty => [|vs /mapM2_truncate_val_type Hvs].
      - apply: (Forall2_mapM2_noerrty Hf_tyin).
        exact: truncate_val_noerrty.
      - rewrite /write_vars. apply: (fold2_noerrty _ write_var_noerrty).
        apply: (Forall2_trans _ Hf_params Hvs) => ???? -> //.
    - apply: (check_cmdP Hgd Hfns') => //;
        last exact: (hoare_fun_rec (spec := spec) p ev).
      move=> e; have := preInv_decl e.
      by rewrite /preInvDeclassify /preInv /liftDeclWithErr !subevent_withErrorP /=.
    - rewrite /finalize_funcall.
      apply: rhoare_noerrty => [s _ | s fs0 _].
      - rewrite -(sem_pexprs_get_var _ (p_globs p)).
        - apply: rbind_noerrty => /=; first by apply: (check_exprs_progress Hgd Hf_res).
          rewrite /dc_truncate_val.
          t_xrbindP => vs. rewrite /sem_pexprs=> Hsem.
          apply rbind_noerrty => //=.
          have Hvs_tyout := (check_exprs_subctype Hf_res Hsem).
          apply (Forall2_mapM2_noerrty Hvs_tyout).
          exact: truncate_val_noerrty.
      - rewrite /dc_truncate_val /=.
        t_xrbindP => vs Hsem vs_truncated /mapM2_truncate_val_type Htrunc <-.
        rewrite -(sem_pexprs_get_var _ (p_globs p)) in Hsem.
        exists fd; split=> //=.
        apply: (Forall2_impl _ Htrunc) => ?? <- //.
Qed.

End PROG.

End WITH_PARAMS.
