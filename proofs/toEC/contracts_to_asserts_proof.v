(* * Correctness of the pass contracts_to_asserts.

   The transformed program, run with its assertions evaluated but its contracts
   not ([withassert_nocontract]), behaves as the source run with its contracts
   evaluated ([withassert]): same results, same failures. Each assertion added
   checks, on the same values, a condition that the semantics of the contracts
   checks at a call, on variables that hold these values: the copies added
   write variables that the functions do not otherwise use ([check_contract],
   the freshness checks), and a variable renamed in place of a parameter of
   the contract holds its value where the assertion reads it. Both programs
   run in the partial mode: a variable that a renaming reads is defined.

   The relation [wiequiv_f] only constrains the runs of its first program
   that do not fail: the two directions are stated separately. From the
   transformed program to the source, the former runs in keep mode, where a
   failing assumption raises an event: the assumptions hold, the precondition
   at the entry of a function on the arguments on which the source checks it,
   the postcondition after a call since the callee checks it. *)

From ITree Require Import ITree ITreeFacts.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype seq ssrnat.
Require Import compiler_util psem psem_facts safety_common_proof.
Require Import contracts_to_asserts normalize_calls_proof.

#[local] Existing Instance progUnit.
#[local] Existing Instance nosubword.
#[local] Existing Instance indirect_c.

Section SYNTAX.

Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).

Lemma fresh_cvarP ii X acc x acc' y :
  fresh_cvar fresh_var_ident ii X acc x = ok (acc', y) ->
  [/\ vtype y = vtype x, ~ Sv.In y X, ~ Sv.In y acc & acc' = Sv.add y acc].
Proof.
rewrite /fresh_cvar; t_xrbindP => /Sv_memP hnin <- <- /=.
by split => //; SvD.fsetdec.
Qed.

Lemma vars_lP (x : var) xs : Sv.In x (vars_l xs) <-> x \in [seq v_var y | y <- xs].
Proof.
elim: xs => [ | y xs ih] /=; first by split => //; SvD.fsetdec.
rewrite in_cons SvD.F.add_iff ih; split.
+ by move=> [-> | ->]; rewrite ?eqxx ?orbT.
by case/orP => [/eqP -> | ->]; auto.
Qed.

(* How a destination of a call is rewritten: itself when it is a variable,
   a fresh variable when it is [_]. *)
Definition dest_of (X acc : Sv.t) (lv : lval) (d : var_i) :=
  lv = Lvar d \/ [/\ exists vi, lv = Lnone vi (vtype d), ~ Sv.In d X & ~ Sv.In d acc].

Lemma call_destsP ii X acc lvs ires acc' ds :
  call_dests fresh_var_ident ii X acc lvs ires = ok (acc', ds) ->
  [seq vtype (v_var d) | d <- ds] = [seq vtype (v_var y) | y <- ires] /\
  List.Forall2 (dest_of X acc) lvs ds.
Proof.
elim: lvs ires acc acc' ds => [ | lv lvs ih] [ | y ires] acc acc' ds //=.
+ by move=> [_ <-].
t_xrbindP => -[acc1 d] hd -[acc2 ds'] /ih [htys hall] _ <- /=.
have hw : forall acc0, Sv.Subset acc acc0 -> List.Forall2 (dest_of X acc0) lvs ds' -> List.Forall2 (dest_of X acc) lvs ds'.
+ move=> acc0 hsub; apply List.Forall2_impl => lv' d' [-> | [h1 h2 h3]]; [by left | right; split => //; SvD.fsetdec].
case: lv hd => //.
+ move=> vi ty; t_xrbindP => /eqP -> /fresh_cvarP [hty hX hacc ?]; subst acc1.
  rewrite hty htys; split => //; constructor; last by apply: hw hall => /=; SvD.fsetdec.
  by right; split => //; exists vi; rewrite hty.
move=> x; t_xrbindP => /eqP hty ??; subst acc1 d.
by rewrite hty htys; split => //; constructor => //; left.
Qed.

Lemma dest_of_vrvs X a lvs ds :
  List.Forall2 (dest_of X a) lvs ds ->
  forall z, Sv.In z (vrvs [seq Lvar x | x <- ds]) -> Sv.In z (vrvs lvs) \/ ~ Sv.In z X.
Proof.
elim => [ | lv d lvs' ds' hd _ ih] z /=; first by rewrite /vrvs /=; SvD.fsetdec.
rewrite !vrvs_cons => /Sv.union_spec [ | /ih]; last by SvD.fsetdec.
by case: hd => [-> | [_ hX _]] /=; [left; SvD.fsetdec | move=> ?; right; SvD.fsetdec].
Qed.

(* A variable of the caller that the call does not write, or a fresh variable
   of the arguments, is not a destination. *)
Lemma dests_not_in X a lvs ds y :
  List.Forall2 (dest_of X a) lvs ds -> Sv.Subset (vrvs lvs) X ->
  Sv.In y X /\ ~ Sv.In y (vrvs lvs) \/ ~ Sv.In y X /\ Sv.In y a ->
  ~ Sv.In y (vars_l ds).
Proof.
elim => [ | lv d lvs' ds' hd _ ih] /=; first by SvD.fsetdec.
rewrite vrvs_cons => hsub hy; have {}ih := ih ltac:(SvD.fsetdec) ltac:(SvD.fsetdec).
case: hd => [? | [_ hX ha]]; last by SvD.fsetdec.
by subst lv; move: hy hsub; rewrite /= /vrv /=; SvD.fsetdec.
Qed.

Context {asm_op : Type} {asmop : asmOp asm_op}.

(* The variables that pass the arguments of a call: a variable of the caller
   that the postcondition does not read or that the call does not write, or a
   fresh variable, which the copies alone write. *)
Lemma call_argsP ii X acc R W xs tys es acc' ys c :
  call_args fresh_var_ident ii X acc R W xs tys es = ok (acc', (ys, c)) ->
  [/\ Sv.Subset acc acc',
      (forall z, Sv.In z (write_c c) -> [/\ ~ Sv.In z X, ~ Sv.In z acc & Sv.In z acc'])
    & Sv.Subset (read_es es) X ->
      List.Forall2 (fun (x y : var_i) =>
        Sv.In y X /\ (Sv.In x R -> ~ Sv.In y W) \/ (~ Sv.In y X /\ Sv.In y acc'))
      xs ys].
Proof.
elim: xs tys es acc acc' ys c => [ | x xs ih] [ | ty tys] [ | e es] acc acc' ys c //=.
+ by move=> [<- <- <-]; split => //; rewrite /write_c /=; SvD.fsetdec.
t_xrbindP => -[acc1 [y c1]] hr -[acc2 [ys' c2]] /ih [hsub hw hall] <- <- <- /=.
rewrite /= in hsub hw.
have [hsub1 hw1 hy] : [/\ Sv.Subset acc acc1,
    (forall z, Sv.In z (write_c c1) -> [/\ ~ Sv.In z X, ~ Sv.In z acc & Sv.In z acc1])
  & Sv.Subset (read_e e) X ->
    Sv.In y X /\ (Sv.In x R -> ~ Sv.In y W) \/ (~ Sv.In y X /\ Sv.In y acc1)].
+ move: hr; case hca: call_arg => [y' | ].
  + move=> [<- <- <-]; split => //; first by rewrite /write_c /=; SvD.fsetdec.
    move=> hX; left; move: hca; rewrite /call_arg; case: e hX => // gx hX.
    case: ifP => // /and3P [hlx _ /orP h] [<-]; split.
    + by move: hX; rewrite read_e_var /read_gvar hlx; SvD.fsetdec.
    move=> hR; case: h => /negP h; first by elim: h; apply/Sv_memP.
    by move=> /Sv_memP.
  t_xrbindP => -[acc0 y0] /fresh_cvarP [_ hX0 hacc ->] <- <- <- /=.
  split; [SvD.fsetdec | | right; split => //; SvD.fsetdec].
  move=> z; rewrite write_c_cons write_Ii write_i_assgn /write_c /= /vrv /=.
  move=> hz; split; SvD.fsetdec.
split; first by SvD.fsetdec.
+ move=> z; rewrite write_c_app => /Sv.union_spec [/hw1 [? ? ?] | /hw [? ? ?]]; split; SvD.fsetdec.
rewrite read_es_cons => hX; constructor; last by apply: hall; SvD.fsetdec.
by case: hy => [ | | [? ?]]; [SvD.fsetdec | left | right; split => //; SvD.fsetdec].
Qed.

Lemma write_c_assert_all ii a_s : Sv.Equal (write_c (assert_all ii a_s)) Sv.empty.
Proof.
elim: a_s => [ | a a_s ih] /=; first by rewrite /write_c.
by rewrite write_c_cons ih write_Ii /=; SvD.fsetdec.
Qed.

(* The shape of the code around a call to a function with a contract. *)
Lemma call_with_contractP ii X acc lvs f es tyin ci acc' c' :
  call_with_contract fresh_var_ident ii X acc lvs f es tyin ci = ok (acc', c') ->
  exists acc1 ys c ds,
  [/\ c' = c ++ assert_all ii (map (rename_assertion (rename_map ci.(f_iparams) ys)) ci.(f_pre))
           ++ MkI ii (Ccall [seq Lvar x | x <- ds] f [seq Plvar x | x <- ys])
           :: assert_all ii (map assume_assertion
                (map (rename_assertion (rename_map (ci.(f_iparams) ++ ci.(f_ires)) (ys ++ ds)))
                   ci.(f_post))),
      call_args fresh_var_ident ii X acc (read_easserts [seq a.2 | a <- ci.(f_post)]) (vrvs lvs)
        ci.(f_iparams) tyin es = ok (acc1, (ys, c)),
      [seq vtype (v_var d) | d <- ds] = [seq vtype (v_var y) | y <- ci.(f_ires)],
      List.Forall2 (dest_of X acc1) lvs ds
    & uniq [seq v_var x | x <- ds]].
Proof.
rewrite /call_with_contract; t_xrbindP => -[acc1 [ys c]] hargs -[acc2 ds] /call_destsP [htyds hds] huds _ <- /=.
by exists acc1, ys, c, ds.
Qed.

Context (p : _uprog).

(* The transformed code writes the variables of the source code and
   auxiliary variables, which are not in [X]. *)
Let Pi (i : instr) := forall X acc acc' c', c2a_i fresh_var_ident p X acc i = ok (acc', c') ->
  forall z, Sv.In z (write_c c') -> Sv.In z (write_I i) \/ ~ Sv.In z X.
Let Pr (ir : instr_r) := forall ii, Pi (MkI ii ir).
Let Pc (c : cmd) := forall X acc acc' c', c2a_c (c2a_i fresh_var_ident p X) acc c = ok (acc', c') ->
  forall z, Sv.In z (write_c c') -> Sv.In z (write_c c) \/ ~ Sv.In z X.

Lemma c2a_write : forall c, Pc c.
Proof.
apply (cmd_rect (Pr := Pr) (Pi := Pi) (Pc := Pc)).
+ done.
+ by move=> X acc acc' c' [_ <-] z; rewrite /write_c /=; auto.
+ move=> i c hi hc X acc acc' c' /=; t_xrbindP => -[acc1 ci] /hi {}hi -[acc2 cc] /hc {}hc _ <- z.
  rewrite write_c_app write_c_cons => /Sv.union_spec [/hi | /hc]; [SvD.fsetdec | SvD.fsetdec].
1-4: by move=> > [_ <-] z; rewrite write_c_cons /write_c /=; left; SvD.fsetdec.
+ move=> e c1 c2 hc1 hc2 ii X acc acc' c' /=; t_xrbindP => -[acc1 c1'] /hc1 {}hc1 -[acc2 c2'] /hc2 {}hc2 _ <- z.
  rewrite write_c_cons /= write_Ii write_i_if write_Ii write_i_if.
  move=> /Sv.union_spec [/Sv.union_spec [/hc1 | /hc2] | ]; [SvD.fsetdec | SvD.fsetdec | rewrite /write_c /=; SvD.fsetdec].
+ move=> v dir lo hi c hc ii X acc acc' c' /=; t_xrbindP => -[acc1 c1'] /hc {}hc _ <- z.
  rewrite write_c_cons /= !write_Ii !write_i_for.
  move=> /Sv.union_spec [/Sv.union_spec [ | /hc] | ]; [SvD.fsetdec | SvD.fsetdec | rewrite /write_c /=; SvD.fsetdec].
+ move=> a c e info c2 hc hc2 ii X acc acc' c' /=; t_xrbindP => -[acc1 c1'] /hc {}hc -[acc2 c2'] /hc2 {}hc2 _ <- z.
  rewrite write_c_cons /= !write_Ii !write_i_while.
  move=> /Sv.union_spec [/Sv.union_spec [/hc | /hc2] | ]; [SvD.fsetdec | SvD.fsetdec | rewrite /write_c /=; SvD.fsetdec].
move=> xs f es ii X acc acc' c' /=.
case: get_fundef => [fd | //].
case: f_contract => [ci | ]; last by move=> [_ <-] z; rewrite write_c_cons /write_c /=; left; SvD.fsetdec.
move=> /call_with_contractP [acc1 [ys [c [ds [-> /call_argsP [_ hc _] _ hds _]]]]] z.
rewrite !write_c_app write_c_cons !write_c_assert_all write_Ii write_i_call.
move=> /Sv.union_spec [/hc [] | ]; first by auto.
move=> /Sv.union_spec [ | /Sv.union_spec [h | ]]; [SvD.fsetdec | | SvD.fsetdec].
by case: (dest_of_vrvs hds h); auto.
Qed.

End SYNTAX.


Section RENAME.

Context
  {asm_op syscall_state : Type} {ep : EstateParams syscall_state}
  {spp : SemPexprParams} {sip : SemInstrParams asm_op syscall_state}.

(* A renamed expression evaluates in [t] as the original one in [s] when each
   variable it reads is read in [t] through the renaming. *)
Section RENAME_E.

Context {sm : SemMode}.
Context (r : Mvar.t var) {wdb : enforce_defined_variables} (gd : glob_decls) (t s : estate) (R : Sv.t).
Hypothesis hmem : emem t = emem s.
Hypothesis hR : forall z, Sv.In z R -> (evm t).[odflt z (Mvar.get r z)] = (evm s).[z].

Let P e :=
  Sv.Subset (read_e e) R -> sem_pexpr gd t (rename_e r e) = sem_pexpr gd s e.

Let Q es :=
  Sv.Subset (read_es es) R ->
  sem_pexprs gd t (map (rename_e r) es) = sem_pexprs gd s es.

Lemma rename_gvarP x :
  Sv.Subset (read_gvar x) R ->
  get_gvar gd (evm t) (rename_gvar r x) = get_gvar gd (evm s) x.
Proof using hR sip.
  rewrite /rename_gvar /get_gvar /read_gvar; case: ifP => hl /= hsub.
  2: by rewrite hl.
  have hx : Sv.In (gv x) R by SvD.fsetdec.
  have := hR hx; rewrite /rename_var /get_var.
  by case: (Mvar.get r (gv x)) => [y|] /= ->.
Qed.

Lemma rename_e_esP : (forall e, P e) * (forall es, Q es).
Proof using hR hmem sip.
  apply: pexprs_ind_pair; split; subst P Q => //=.
  - move=> e he es hes; rewrite read_es_cons => hsub.
    rewrite he ?hes //; SvD.fsetdec.
  - move=> x hsub; apply rename_gvarP; rewrite /read_e /= in hsub; SvD.fsetdec.
  - move=> al aa sz x e he hsub; rewrite /read_e /= read_eE in hsub.
    rewrite rename_gvarP ?he //; rewrite /read_e; SvD.fsetdec.
  - move=> aa sz len x e he hsub; rewrite /read_e /= read_eE in hsub.
    rewrite rename_gvarP ?he //; rewrite /read_e; SvD.fsetdec.
  - by move=> al sz e he hsub; rewrite he // hmem.
  - by move=> op e he hz; rewrite he.
  - move=> op e1 he1 e2 he2 hsub; rewrite /read_e /= read_eE in hsub.
    rewrite he1 ?he2 //; rewrite /read_e; SvD.fsetdec.
  - by move=> op es hes hz; rewrite -!/(sem_pexprs _ _ _) hes.
  move=> ty e he e1 he1 e2 he2 hsub; rewrite /read_e /= !read_eE in hsub.
  rewrite he ?he1 ?he2 //; rewrite /read_e; SvD.fsetdec.
Qed.

End RENAME_E.

(* [vt] holds, in the variables renamed by [r], the values of [vs] in the
   variables of [R]. *)
Definition ren_on (r : Mvar.t var) (R : Sv.t) (vt vs : Vm.t) :=
  forall z, Sv.In z R ->
    vtype (odflt z (Mvar.get r z)) = vtype z /\
    Vm.get (sm := partial) vt (odflt z (Mvar.get r z)) = Vm.get (sm := partial) vs z.

Lemma rename_eassertP r gd (t s : estate) R a :
  emem t = emem s -> ren_on r R (evm t) (evm s) -> Sv.Subset (read_eassert a) R ->
  sem_eassert gd t (rename_eassert r a) = sem_eassert gd s a.
Proof using sip.
move=> hmem hR.
have hR' : forall z, Sv.In z R -> Vm.get (sm := total) (evm t) (odflt z (Mvar.get r z)) = Vm.get (sm := total) (evm s) z.
+ by move=> z /hR [hty heq]; apply Vm.get_eq_mode.
have [he hes] := rename_e_esP (sm := total) (wdb := true) gd hmem hR'.
elim: a => /=.
+ by move=> e; rewrite read_eassert_Pexpr => /he ->.
+ by move=> o es; rewrite read_eassert_PappN => /hes; rewrite /sem_pexprs => ->.
+ move=> x; rewrite read_eassert_Pis_var_init => hsub.
  have [_ ] := hR x ltac:(SvD.fsetdec).
  by rewrite /is_var_init /rename_var; case: Mvar.get => [y|] /= ->.
+ move=> e1 e2; rewrite read_eassert_Pis_mem_init => hsub.
  rewrite (he e1); last by SvD.fsetdec.
  by rewrite (he e2) ?hmem //; SvD.fsetdec.
move=> a1 ih1 a2 ih2; rewrite read_eassert_Pand => hsub.
by rewrite ih1 ?ih2 //; SvD.fsetdec.
Qed.

(* Writing values in the variables [xs] of the contract, [vt] holding them in
   their renamings [ys] when they are in [Q]: the renaming relates [vt] and
   the state written on the variables written in [Q] and on those of [R] not
   written. *)
Lemma ren_on_write m R Q xs ys vs (s s' : estate) vt :
  ren_on m R vt (evm s) ->
  [seq vtype (v_var y) | y <- ys] = [seq vtype (v_var x) | x <- xs] ->
  write_vars (wdb := true) xs vs s = ok s' ->
  List.Forall2 (fun (xy : var_i * var_i) v => Sv.In xy.1 Q ->
     Vm.get (sm := partial) vt xy.2 = vm_truncate_val (eval_atype (vtype xy.1)) v) (zip xs ys) vs ->
  ren_on (foldl (fun m xy => Mvar.set m (v_var xy.1) (v_var xy.2)) m (zip xs ys))
    (Sv.union (Sv.inter (vars_l xs) Q) (Sv.diff R (vars_l xs))) vt (evm s').
Proof using asm_op ep sip spp syscall_state.
elim: xs ys vs m R s => [ | x xs ih] [ | y ys] [ | v vs] //= m R s.
+ by move=> h _ [<-] _ z hz; apply h; SvD.fsetdec.
move=> h [hty htys]; t_xrbindP => s1 /write_varP [-> _ _] hw /List.Forall2_cons_iff [hv hall].
set R1 := if Sv.mem x Q then Sv.add x R else Sv.remove x R.
have := ih ys vs (Mvar.set m x y) R1 _ _ htys hw hall.
have hR1 : forall z, Sv.In z R1 -> (z = v_var x /\ Sv.In x Q) \/ (z <> v_var x /\ Sv.In z R).
+ move=> z; rewrite /R1; case: Sv_memP => hxQ hz.
  + by case: (z =P v_var x) => [-> | hne]; [left | right; split => //; SvD.fsetdec].
  by right; split; SvD.fsetdec.
have h1 : ren_on (Mvar.set m x y) R1 vt (evm s).[x <- v].
+ move=> z /hR1 [[-> hxQ] | [hne hz]]; rewrite Mvar.setP.
  + by rewrite eqxx /= Vm.setP_eq hv // hty.
  by rewrite (introF eqP (nesym hne)) /= Vm.setP_neq; [apply h | apply/eqP; exact: nesym hne].
move=> /(_ h1) h2 z hz; apply: h2; move: hz; rewrite /R1; case: Sv_memP => ?; SvD.fsetdec.
Qed.

(* The values held by the renamings of the variables written. *)
Lemma forall2_zip_get Q (P : var_i -> var_i -> Prop) (xs ys : seq var_i) vs (vt0 vt : Vm.t) :
  [seq vtype (v_var y) | y <- ys] = [seq vtype (v_var x) | x <- xs] ->
  List.Forall2 P xs ys ->
  (forall x y, P x y -> Sv.In x Q -> Vm.get (sm := partial) vt y = Vm.get (sm := partial) vt0 y) ->
  List.Forall2 (fun (y : var_i) v =>
    Vm.get (sm := partial) vt0 y = vm_truncate_val (eval_atype (vtype y)) v) ys vs ->
  List.Forall2 (fun (xy : var_i * var_i) v => Sv.In xy.1 Q ->
    Vm.get (sm := partial) vt xy.2 = vm_truncate_val (eval_atype (vtype xy.1)) v) (zip xs ys) vs.
Proof.
move=> + hP hfr; elim: hP vs => [ | x y xs' ys' hxy _ ih] [ | v vs] //=.
+ by move=> _ h; inversion h.
+ by move=> _ h; inversion h.
move=> [hty htys] /List.Forall2_cons_iff [hv hvs].
constructor; last exact: ih.
by move=> /= hx; rewrite (hfr _ _ hxy hx) hv hty.
Qed.

Lemma forall2_trunc (vm : Vm.t) (ys : seq var_i) vs :
  List.Forall2 (fun (y : var_i) v => Vm.get (sm := partial) vm y = v /\ is_defined v) ys vs ->
  map type_of_val vs = [seq eval_atype (vtype (v_var y)) | y <- ys] ->
  List.Forall2 (fun (y : var_i) v =>
    Vm.get (sm := partial) vm y = vm_truncate_val (eval_atype (vtype y)) v) ys vs.
Proof.
elim => [ | y v ys' vs' [hy _] _ ih] //= [hv /ih h]; constructor => //.
by rewrite vm_truncate_val_eq.
Qed.

Lemma truncate_types tys vs vs' :
  mapM2 ErrType truncate_val tys vs = ok vs' -> map type_of_val vs' = tys.
Proof.
elim: tys vs vs' => [ | ty tys ih] [ | v vs] vs' //=; first by move=> [<-].
by t_xrbindP => v' /truncate_val_has_type <- vs'' /ih <- <-.
Qed.

Lemma ren_on_empty R vt vs :
  (forall z, Sv.In z R -> Vm.get (sm := partial) vt z = Vm.get (sm := partial) vs z) ->
  ren_on (Mvar.empty var) R vt vs.
Proof. by move=> h z hz; rewrite Mvar.get0 /=; split => //; apply h. Qed.

Lemma rename_map_cat xs1 xs2 ys1 ys2 :
  size xs1 = size ys1 ->
  rename_map (xs1 ++ xs2) (ys1 ++ ys2) =
  foldl (fun m xy => Mvar.set m (v_var xy.1) (v_var xy.2)) (rename_map xs1 ys1) (zip xs2 ys2).
Proof. by move=> h; rewrite /rename_map zip_cat // foldl_cat. Qed.

Lemma write_vars_get_uniq xs vs (s s' : estate) :
  uniq [seq v_var x | x <- xs] -> write_vars (wdb := true) xs vs s = ok s' ->
  List.Forall2 (fun (x : var_i) v =>
    Vm.get (sm := partial) (evm s') x = vm_truncate_val (eval_atype (vtype x)) v) xs vs.
Proof using ep spp syscall_state.
elim: xs vs s => [ | x xs ih] [ | v vs] //= s.
move=> /andP [hx hu]; t_xrbindP => s1 /write_varP [-> _ _] hw; constructor; last exact: ih hw.
rewrite -(write_vars_eq_ex hw) /=; first by rewrite Vm.setP_eq.
by move=> /sv_of_listP; rewrite (negbTE hx).
Qed.

Lemma sem_pexprs_lvars gd (s : estate) (ys : seq var_i) vs :
  sem_pexprs (sm := partial) (wdb := true) gd s [seq Plvar y | y <- ys] = ok vs ->
  List.Forall2 (fun (y : var_i) v => Vm.get (sm := partial) (evm s) y = v /\ is_defined v) ys vs.
Proof.
rewrite sem_pexprs_get_var; elim: ys vs => [ | y ys ih] vs /=; first by move=> [<-].
t_xrbindP => v hv vs' /ih hall <-; constructor => //.
by move: hv; rewrite /get_var; t_xrbindP => hd <-.
Qed.

Lemma truncate_get_var {sm : SemMode} vm (x : var) v :
  get_var (sm := sm) (wdb := true) vm x = ok v -> truncate_val (eval_atype (vtype x)) v = ok v.
Proof.
move=> hg; have [/= hd] := get_var_compat hg.
rewrite /compat_val /compat_ctype /= hd /= => /eqP hty.
by case: v {hg} hd hty => //= [b|z|len a|ws w] _ <-; rewrite /truncate_val /= ?to_arrK ?truncate_word_u.
Qed.

Lemma get_var_is_typed vm (xs : seq var_i) vs :
  get_var_is (sm := partial) (wdb := true) vm xs = ok vs ->
  mapM2 ErrType truncate_val [seq eval_atype (vtype (v_var x)) | x <- xs] vs = ok vs.
Proof.
elim: xs vs => [ | x xs ih] vs /=; first by move=> [<-].
by t_xrbindP => v hv vs' /ih hvs <- /=; rewrite (truncate_get_var hv) hvs.
Qed.

Lemma write_vars_get xs vs (s s' : estate) :
  uniq [seq v_var x | x <- xs] ->
  map type_of_val vs = [seq eval_atype (vtype (v_var x)) | x <- xs] ->
  write_vars (wdb := true) xs vs s = ok s' ->
  List.Forall2 (fun (x : var_i) v => Vm.get (sm := partial) (evm s') x = v) xs vs.
Proof using ep spp syscall_state.
move=> hu hty /(write_vars_get_uniq hu); elim: {hu} xs vs hty => [ | x xs ih] [ | v vs] //= [hv hvs].
by move=> /List.Forall2_cons_iff [h /(ih _ hvs) hall]; constructor => //; rewrite h vm_truncate_val_eq.
Qed.

Lemma forall2_eq_on (A B : var -> value) R (xs : seq var_i) vs :
  List.Forall2 (fun (x : var_i) v => Sv.In x R -> A x = v) xs vs ->
  List.Forall2 (fun (x : var_i) v => B x = v) xs vs ->
  forall z, Sv.In z (vars_l xs) -> Sv.In z R -> A z = B z.
Proof using asm_op ep sip spp syscall_state.
elim: xs vs => [ | x xs ih] [ | v vs] hA hB z /=; try by inversion hA.
+ by SvD.fsetdec.
move: hA hB => /List.Forall2_cons_iff [hA hAs] /List.Forall2_cons_iff [hB hBs].
case: (z =P v_var x) => [-> _ hR | hne hz]; first by rewrite hA // hB.
by apply: (ih _ hAs hBs z); SvD.fsetdec.
Qed.

Lemma write_vars_typed xs vs (s : estate) :
  map type_of_val vs = [seq eval_atype (vtype (v_var x)) | x <- xs] ->
  List.forallb is_defined vs ->
  exists s', write_vars (wdb := true) xs vs s = ok s'.
Proof.
elim: xs vs s => [ | x xs ih] [ | v vs] //= s; first by move=> _ _; exists s.
move=> [hv hvs] /andP [hd hds].
rewrite write_var_truncate //; last by rewrite -hv; apply truncatable_type_of.
+ exact: ih.
by rewrite /DB /= hd.
Qed.

Context {wa : WithAssert} {sm : SemMode}.

(* The copies before a call, run: the fresh variables alone are written, and
   when the variables passed evaluate, the arguments evaluate before the
   copies to values whose truncations they are. *)
Lemma call_args_ts fresh_var_ident (P : uprog) ev ii X acc R W xs tys es acc' ys c (t t1 : estate) :
  call_args fresh_var_ident ii X acc R W xs tys es = ok (acc', (ys, c)) ->
  [seq vtype (v_var x) | x <- xs] = tys ->
  Sv.Subset (read_es es) X ->
  esem P ev c t = ok t1 ->
  [/\ escs t1 = escs t, emem t1 = emem t,
      (forall z, Sv.In z X \/ Sv.In z acc ->
         Vm.get (sm := partial) (evm t1) z = Vm.get (sm := partial) (evm t) z)
    & forall vt, sem_pexprs (wdb := true) (p_globs P) t1 [seq Plvar y | y <- ys] = ok vt ->
        exists2 vs, sem_pexprs (wdb := true) (p_globs P) t es = ok vs &
          mapM2 ErrType truncate_val (map eval_atype tys) vs = ok vt].
Proof.
elim: xs tys es acc acc' ys c t t1 => [ | x xs ih] [ | ty tys] [ | e es] acc acc' ys c t t1 //=.
+ move=> [_ <- <-] _ _ [<-].
  by split => //; move=> vt [<-]; exists [::].
t_xrbindP => -[acc1 [y c1]] hr -[acc2 [ys0 c2]] /= hrec ? <- <- [hxty htys]; rewrite read_es_cons => hX.
rewrite esem_cat; t_xrbindP => t2 hc1 hc2.
have hXes : Sv.Subset (read_es es) X by SvD.fsetdec.
have [hs2 hm2 hf2 hv2] := ih _ _ _ _ _ _ _ _ hrec htys hXes hc2.
move: hr; case hca: call_arg => [y' | ].
+ move=> [? ? ?]; subst acc1 y c1; move: hc1 => [?]; subst t2.
  move: hca; rewrite /call_arg; case: e hX => // gx hX; case: ifP => // /and3P [hlx /eqP hty _] [?].
  subst y'.
  have hyX : Sv.In (gv gx) X by move: hX; rewrite read_e_var /read_gvar hlx; SvD.fsetdec.
  split => // vt /=; t_xrbindP => v0 hv0 vt' hvt' <-.
  have [vs hvs htr] := hv2 _ hvt'.
  have heq : Vm.get (evm t1) (gv gx) = Vm.get (evm t) (gv gx).
  + by apply: Vm.get_eq_mode => //; apply: hf2; left.
  have hg : get_var (wdb := true) (evm t) (gv gx) = ok v0.
  + by move: hv0; rewrite /get_gvar /= /get_var heq.
  exists (v0 :: vs); first by rewrite /= /get_gvar hlx hg hvs.
  by rewrite /= -hty (truncate_get_var hg) htr.
t_xrbindP => -[acc0 y0] /fresh_cvarP [hty0 hX0 hacc0 ->] /= ? ? ?; subst acc1 y c1.
move: hc1; rewrite /esem /= /sem_assgn; t_xrbindP => _ v hv v' htr /write_varP [-> _ _] ?; subst t2.
have hneq : forall z, Sv.In z X \/ Sv.In z acc -> v_var y0 != z.
+ by move=> z [] hz; apply/eqP => ?; subst z.
split => //.
+ by move=> z hz; rewrite hf2; [rewrite /= Vm.setP_neq //; exact: hneq | case: hz; [left | right; SvD.fsetdec]].
move=> vt /=; t_xrbindP => v0 hv0 vt' hvt' <-.
have [vs hvs htr'] := hv2 _ hvt'.
have ht1 : Vm.get (sm := partial) (evm t1) y0 = v'.
+ rewrite hf2; last by right; SvD.fsetdec.
  rewrite /= Vm.setP_eq vm_truncate_val_eq // hty0 hxty; exact: truncate_val_has_type htr.
have ? : v0 = v'.
+ move: hv0; rewrite /get_gvar /= /get_var Vm.getE ht1 (truncate_val_defined htr) /=.
  by rewrite andbF; t_xrbindP.
subst v0; exists (v :: vs); last by rewrite /= htr htr'.
have hes : sem_pexprs (wdb := true) (p_globs P) t es = ok vs.
+ rewrite -hvs; apply: eq_on_sem_pexprs => //= z hz; apply: Vm.get_eq_mode => //.
  by rewrite Vm.setP_neq //; apply: hneq; left; SvD.fsetdec.
by rewrite hv hes.
Qed.

(* The copies before a call run when the arguments evaluate and can be
   truncated; the variables passed then hold the truncated arguments. *)
Lemma call_args_st fresh_var_ident (P : uprog) ev ii X acc R W xs tys es acc' ys c (t : estate) vs vargs :
  call_args fresh_var_ident ii X acc R W xs tys es = ok (acc', (ys, c)) ->
  [seq vtype (v_var x) | x <- xs] = tys ->
  Sv.Subset (read_es es) X ->
  sem_pexprs (wdb := true) (p_globs P) t es = ok vs ->
  mapM2 ErrType truncate_val (map eval_atype tys) vs = ok vargs ->
  exists2 t1, esem P ev c t = ok t1 &
  [/\ escs t1 = escs t, emem t1 = emem t,
      (forall z, Sv.In z X \/ Sv.In z acc ->
         Vm.get (sm := partial) (evm t1) z = Vm.get (sm := partial) (evm t) z)
    & sem_pexprs (wdb := true) (p_globs P) t1 [seq Plvar y | y <- ys] = ok vargs].
Proof.
elim: xs tys es acc acc' ys c t vs vargs => [ | x xs ih] [ | ty tys] [ | e es] acc acc' ys c t vs vargs //=.
+ by move=> [_ <- <-] _ _ [<-] [<-]; exists t.
t_xrbindP => -[acc1 [y c1]] hr -[acc2 [ys0 c2]] /= hrec ? <- <- [hxty htys]; rewrite read_es_cons => hX.
t_xrbindP => v hv vs' hvs' <- /=; t_xrbindP => v' htr vargs' htr' <-.
have hXes : Sv.Subset (read_es es) X by SvD.fsetdec.

move: hr; case hca: call_arg => [y' | ].
+ move=> [? ? ?]; subst acc1 y c1.
  move: hca; rewrite /call_arg; case: e hX hv => // gx hX hv; case: ifP => // /and3P [hlx /eqP hty _] [?].
  subst y'.
  have hyX : Sv.In (gv gx) X by move: hX; rewrite read_e_var /read_gvar hlx; SvD.fsetdec.
  have hg : get_var (wdb := true) (evm t) (gv gx) = ok v by move: hv => /=; rewrite /get_gvar hlx.
  move: htr; rewrite -hty (truncate_get_var hg) => -[?]; subst v'.
  have [t1 hc2 [hs1 hm1 hf1 hv1]] := ih _ _ _ _ _ _ _ _ _ hrec htys hXes hvs' htr'.
  exists t1 => //; split => //.
  have heq : Vm.get (evm t1) (gv gx) = Vm.get (evm t) (gv gx).
  + by apply: Vm.get_eq_mode => //; apply: hf1; left.
  by rewrite /get_gvar /= /get_var heq -/(get_var (wdb := true) (evm t) (gv gx)) hg /= hv1.
t_xrbindP => -[acc0 y0] /fresh_cvarP [hty0 hX0 hacc0 ->] /= ? ? ?; subst acc1 y c1.
set t2 := with_vm t (evm t).[y0 <- v'].
have htyv : type_of_val v' = eval_atype (vtype y0) by rewrite hty0 hxty; exact: truncate_val_has_type htr.
have hw : write_var (wdb := true) y0 v' t = ok t2.
+ apply write_var_truncate; first by apply: truncate_val_DB htr.
  by rewrite -htyv; apply truncatable_type_of.
have hneq : forall z, Sv.In z X \/ Sv.In z acc -> v_var y0 != z.
+ by move=> z [] hz; apply/eqP => ?; subst z.
have hvs2 : sem_pexprs (wdb := true) (p_globs P) t2 es = ok vs'.
+ rewrite -hvs'; apply: eq_on_sem_pexprs => //= z hz; apply: Vm.get_eq_mode => //.
  by rewrite Vm.setP_neq //; apply: hneq; left; SvD.fsetdec.
have [t1 hc2 [hs1 hm1 hf1 hv1]] := ih _ _ _ _ _ _ _ _ _ hrec htys hXes hvs2 htr'.
exists t1.
+ by rewrite esem_cat /esem /= /sem_assgn hv /= htr /= hw /= -/(esem P ev c2 t2) hc2.
split => //.
+ by move=> z hz; rewrite hf1; [rewrite /= Vm.setP_neq //; exact: hneq | case: hz; [left | right; SvD.fsetdec]].
have ht1 : Vm.get (sm := partial) (evm t1) y0 = v'.
+ rewrite hf1; last by right; SvD.fsetdec.
  by rewrite /= Vm.setP_eq vm_truncate_val_eq.
rewrite /get_gvar /= /get_var Vm.getE ht1 (truncate_val_defined htr) /= andbF /=.
by rewrite (truncate_val_defined htr) /= hv1.
Qed.

(* The variables passed have the types of the parameters; the copies are
   assignments. *)
Lemma call_args_vtype fresh_var_ident ii X acc R W xs tys es acc' ys c :
  call_args fresh_var_ident ii X acc R W xs tys es = ok (acc', (ys, c)) ->
  [seq vtype (v_var x) | x <- xs] = tys ->
  [/\ [seq vtype (v_var y) | y <- ys] = tys & all basic_i c].
Proof.
elim: xs tys es acc acc' ys c => [ | x xs ih] [ | ty tys] [ | e es] acc acc' ys c //=.
+ by move=> [_ <- <-].
t_xrbindP => -[acc1 [y c1]] hr -[acc2 [ys' c2]] /= hrec ? <- <- [hx htys] /=.
have [-> hb] := ih _ _ _ _ _ _ hrec htys.
rewrite all_cat hb andbT; move: hr; case hca: call_arg => [y' | ].
+ move=> [_ <- <-] /=; split => //; move: hca; rewrite /call_arg; case: e => // gx.
  by case: ifP => // /and3P [_ /eqP <- _] [<-].
by t_xrbindP => -[? ?] /fresh_cvarP [hty _ _ _] _ <- <- /=; rewrite hty hx.
Qed.

(* The copies [xs_k := es_k] for the [xs_k] in [R], the [xs] pairwise distinct
   and read by no [es]: they run when the [es] evaluate and can be truncated,
   write the selected [xs] alone, which then hold the truncated values. *)
Lemma copy_es_sel (P : uprog) ev ii R xs tys es vs vargs (t : estate) :
  uniq [seq v_var x | x <- xs] ->
  (forall x, Sv.In x (vars_l xs) -> ~ Sv.In x (read_es es)) ->
  [seq vtype (v_var x) | x <- xs] = tys ->
  sem_pexprs (wdb := true) (p_globs P) t es = ok vs ->
  mapM2 ErrType truncate_val (map eval_atype tys) vs = ok vargs ->
  exists2 t1, esem P ev (copy_es ii R xs tys es) t = ok t1 &
  [/\ escs t1 = escs t, emem t1 = emem t,
      (forall z, ~ Sv.In z (vars_l xs) ->
         Vm.get (sm := partial) (evm t1) z = Vm.get (sm := partial) (evm t) z)
    & List.Forall2 (fun (x : var_i) v => Sv.In x R -> Vm.get (sm := partial) (evm t1) x = v)
        xs vargs].
Proof.
elim: xs tys es vs vargs t => [ | x xs ih] [ | ty tys] [ | e es] vs vargs t //=.
+ by move=> _ _ _ [<-] [<-]; exists t.
+ by move=> _ _ _; t_xrbindP => ? _ ? _ <-.
+ by move=> _ _ _ [<-].
move=> /andP [hx hu] hdis [hxty htys]; t_xrbindP => v hv vs' hvs' <- /=.
t_xrbindP => v' htr vargs' htr' <-.
rewrite /copy_es /= -/(copy_es ii R xs tys es).
have hdis' : forall x0, Sv.In x0 (vars_l xs) -> ~ Sv.In x0 (read_es es).
+ by move=> x0 hx0; have := hdis x0; rewrite read_es_cons; SvD.fsetdec.
have hxe : ~ Sv.In x (read_es es) by have := hdis x; rewrite read_es_cons; SvD.fsetdec.
have hxs : ~ Sv.In x (vars_l xs) by move=> /vars_lP; rewrite (negbTE hx).
case: ifP => hxR /=.
+ set t2 := with_vm t (evm t).[x <- v'].
  have htyv : type_of_val v' = eval_atype (vtype x) by rewrite hxty; exact: truncate_val_has_type htr.
  have hw : write_var (wdb := true) x v' t = ok t2.
  + apply write_var_truncate; first by apply: truncate_val_DB htr.
    by rewrite -htyv; apply truncatable_type_of.
  have hvs2 : sem_pexprs (wdb := true) (p_globs P) t2 es = ok vs'.
  + rewrite -hvs'; apply: eq_on_sem_pexprs => //= z hz; apply: Vm.get_eq_mode => //.
    by rewrite Vm.setP_neq //; apply/eqP => ?; subst z.
  have [t1 hc [hs1 hm1 hf1 hall]] := ih _ _ _ _ _ hu hdis' htys hvs2 htr'.
  exists t1.
  + by rewrite /esem /= /sem_assgn hv /= htr /= hw /= -/(esem P ev (copy_es ii R xs tys es) t2) hc.
  split => //.
  + move=> z hz; rewrite hf1; last by SvD.fsetdec.
    by rewrite /= Vm.setP_neq //; apply/eqP => ?; subst z; SvD.fsetdec.
  constructor => // _; rewrite hf1 // /= Vm.setP_eq vm_truncate_val_eq //.
have [t1 hc [hs1 hm1 hf1 hall]] := ih _ _ _ _ _ hu hdis' htys hvs' htr'.
exists t1 => //; split => //.
+ by move=> z hz; apply: hf1; SvD.fsetdec.
by constructor => // /Sv_memP; rewrite hxR.
Qed.


(* The destinations of a call written in the target, each a variable or a
   fresh variable for [_], and in the source. *)
Lemma dests_write_ts gd X Y a lvs ds vs (t s t' : estate) :
  Sv.Subset Y X ->
  List.Forall2 (dest_of X a) lvs ds ->
  st_eq_on Y t s ->
  write_lvals (wdb := true) gd t [seq Lvar x | x <- ds] vs = ok t' ->
  exists2 s', write_lvals (wdb := true) gd s lvs vs = ok s' & st_eq_on Y t' s'.
Proof.
move=> hYX hds; elim: hds vs t s => [ | lv d lvs' ds' hd _ ih] [ | v vs] t s hts //=.
+ by move=> [<-]; exists s.
t_xrbindP => t1 hw1 hws.
case: hd => [-> | [[vi ->] hdX _]] /=.
+ move: hw1 => /write_varP [? hdb htr]; subst t1.
  rewrite (write_var_truncate hdb htr) /=.
  apply: ih hws; case: hts => h1 h2 h3; split => //= z hz.
  by rewrite !Vm.setP; case: eqP => // _; apply h3.
move: hw1 => /write_varP [? hdb htr]; subst t1.
rewrite /write_none hdb htr /=.
apply: ih hws; case: hts => h1 h2 h3; split => //= z hz.
rewrite Vm.setP_neq; first by apply h3.
apply/eqP => ?; subst z; move: hz hYX hdX; clear; SvD.fsetdec.
Qed.

Lemma dests_write_st gd X Y a lvs ds vs (s t s' : estate) :
  Sv.Subset Y X ->
  List.Forall2 (dest_of X a) lvs ds ->
  st_eq_on Y s t ->
  write_lvals (wdb := true) gd s lvs vs = ok s' ->
  exists2 t', write_lvals (wdb := true) gd t [seq Lvar x | x <- ds] vs = ok t' & st_eq_on Y s' t'.
Proof.
move=> hYX hds; elim: hds vs t s => [ | lv d lvs' ds' hd _ ih] [ | v vs] t s hts //=.
+ by move=> [<-]; exists t.
t_xrbindP => s1 hw1 hws.
case: hd hw1 => [-> | [[vi ->] hdX _]] /=.
+ move=> /write_varP [? hdb htr]; subst s1.
  rewrite (write_var_truncate hdb htr) /=.
  apply: ih hws; case: hts => h1 h2 h3; split => //= z hz.
  by rewrite !Vm.setP; case: eqP => // _; apply h3.
rewrite /write_none; t_xrbindP => htr hdb ?; subst s1.
rewrite (write_var_truncate hdb htr) /=.
apply: ih hws; case: hts => h1 h2 h3; split => //= z hz.
rewrite Vm.setP_neq; first by apply h3.
apply/eqP => ?; subst z; move: hz hYX hdX; clear; SvD.fsetdec.
Qed.

Lemma write_vars_eq_on2 xs vs (s1 s2 s1' s2' : estate) Z :
  write_vars (wdb := true) xs vs s1 = ok s1' -> write_vars (wdb := true) xs vs s2 = ok s2' ->
  evm s1 =[Z] evm s2 -> evm s1' =[Sv.union (vars_l xs) Z] evm s2'.
Proof.
elim: xs vs s1 s2 Z => [ | x xs ih] [ | v vs] //= s1 s2 Z.
+ by move=> [<-] [<-] h z hz; apply h; clear -hz; SvD.fsetdec.
t_xrbindP => t1 /write_varP [-> _ _] h1 t2 /write_varP [-> _ _] h2 heq.
have := ih _ _ _ (Sv.add x Z) h1 h2.
move=> h; apply: eq_onI (h _); first by clear; SvD.fsetdec.
move=> z hz /=; rewrite !Vm.setP; case: eqP => // hne; apply heq; clear -hz hne; SvD.fsetdec.
Qed.

Lemma write_vars_scs_mem (wdb : enforce_defined_variables) xs vs (s s' : estate) :
  write_vars xs vs s = ok s' -> escs s' = escs s /\ emem s' = emem s.
Proof.
elim: xs vs s => [ | x xs ih] [ | v vs] //= s; first by move=> [<-].
by t_xrbindP => s1 /write_varP [-> _ _] /ih [-> ->].
Qed.

Lemma get_var_is_partial (wdb : enforce_defined_variables) vm xs vs :
  get_var_is (sm := partial) vm xs = ok vs -> List.forallb is_defined vs ->
  get_var_is (sm := sm) vm xs = ok vs.
Proof.
elim: xs vs => [ | x xs ih] vs /=; first by move=> [<-].
t_xrbindP => v hv vs' /ih{}ih <- /= /andP [hd /ih ->].
move: hv; rewrite /get_var; t_xrbindP => _ hv.
have heq : Vm.get (sm := sm) vm x = v by rewrite Vm.getE hv hd andbF.
by rewrite heq hd orbT.
Qed.

(* The variables written read back the values written, when they are
   pairwise distinct and the values are defined and of their types. *)
Lemma write_vars_read gd xs vs (s s' : estate) :
  uniq [seq v_var x | x <- xs] ->
  List.map type_of_val vs = [seq eval_atype (vtype (v_var x)) | x <- xs] ->
  List.forallb is_defined vs ->
  write_vars (wdb := true) xs vs s = ok s' ->
  sem_pexprs (wdb := true) gd s' [seq Plvar x | x <- xs] = ok vs.
Proof.
move=> hu htys hdef hw; rewrite sem_pexprs_get_var; apply get_var_is_partial => //.
elim: xs vs s hu htys hdef hw => [ | x xs ih] [ | v vs] //= s.
move=> /andP [hx hu] [htv htvs] /andP [hdv hdvs]; t_xrbindP => s1 /write_varP [-> hdb htr] hw.
rewrite (write_vars_get_varP_neq _ _ hw); last first.
+ move: hx; elim: (xs) => //= y ys ihy; rewrite in_cons negb_or => /andP [h1 /ihy ->]; rewrite eq_sym h1.
  done.
rewrite /= get_var_eq //= hdv /= (ih _ _ hu htvs hdvs hw) /= vm_truncate_val_eq //.
Qed.

Lemma mapM2_truncate_defined tys vs vargs :
  mapM2 ErrType truncate_val tys vs = ok vargs -> List.forallb is_defined vargs.
Proof.
elim: tys vs vargs => [ | ty tys ih] [ | v vs] vargs //=; first by move=> [<-].
by t_xrbindP => v' /truncate_val_defined hd vargs' /ih hds <- /=; rewrite hd.
Qed.

Lemma mapM2_truncate_idem tys vs vargs :
  mapM2 ErrType truncate_val tys vs = ok vargs -> mapM2 ErrType truncate_val tys vargs = ok vargs.
Proof.
elim: tys vs vargs => [ | ty tys ih] [ | v vs] vargs //=; first by move=> [<-].
by t_xrbindP => v' /truncate_val_idem hv vargs' /ih hvs <- /=; rewrite hv hvs.
Qed.

Lemma res_ren_vtype (xs rs : seq var_i) tys :
  size xs = size rs -> [seq vtype (v_var x) | x <- xs] = tys ->
  [seq vtype (v_var y) | y <- res_ren xs rs tys] = [seq vtype (v_var x) | x <- xs].
Proof.
elim: xs rs tys => [ | x xs ih] [ | r rs] [ | ty tys] //= [/ih{}ih] [hx /ih].
rewrite /res_ren /= -/(res_ren xs rs tys) => ->; congr cons.
by case: (vtype r =P ty) => [-> | _].
Qed.

(* At the exit, the variables that hold the results for the postcondition:
   the results of the function of the right type, the copies of the others. *)
Lemma exit_vals Q C (xs rs : seq var_i) tys vs vr (vm : Vm.t) :
  [seq vtype (v_var x) | x <- xs] = tys ->
  List.Forall2 (fun (r : var_i) v => Vm.get (sm := partial) vm r = v /\ is_defined v) rs vs ->
  mapM2 ErrType truncate_val (map eval_atype tys) vs = ok vr ->
  List.Forall2 (fun (x : var_i) v => Sv.In x C -> Vm.get (sm := partial) vm x = v) xs vr ->
  Sv.Subset (Sv.inter Q (vars_l (res_cast xs rs tys))) C ->
  List.Forall2 (fun (xy : var_i * var_i) v => Sv.In xy.1 Q ->
    Vm.get (sm := partial) vm xy.2 = vm_truncate_val (eval_atype (vtype xy.1)) v)
    (zip xs (res_ren xs rs tys)) vr.
Proof using asm_op ep sip sm spp syscall_state wa.
elim: xs rs tys vs vr => [ | x xs ih] [ | r rs] [ | ty tys] [ | v vs] vr //=.
1,2: by move=> _ _ [<-].
+ by move=> _ h; inversion h.
move=> [hx htys] /List.Forall2_cons_iff [[hr hd] hrs]; t_xrbindP => w htr vr' htr' <-.
move=> /List.Forall2_cons_iff [hw hws] hsub.
rewrite /res_ren /= -/(res_ren xs rs tys); constructor; last first.
+ apply: ih htys hrs htr' hws _; apply: SvP.MP.subset_trans hsub.
  by rewrite /res_cast /=; case: ifP => _ /=; SvD.fsetdec.
case: eqP => [hrt | hrt] /= hxQ.
+ have := Vm.getP (sm := partial) vm r; rewrite hr /compat_val /compat_ctype hd /= => /eqP htv.
  have ? := truncate_val_subctype_eq htr ltac:(by rewrite htv hrt; apply subctype_refl); subst w.
  by rewrite vm_truncate_val_eq // htv hrt hx.
rewrite hw; first by rewrite vm_truncate_val_eq // hx; exact: truncate_val_has_type htr.
apply: hsub; rewrite /res_cast /=; case: eqP => //= _; SvD.fsetdec.
Qed.

(* The copies write the variables copied alone. *)
Lemma copy_es_frame (P : uprog) ev ii R xs tys es (t t' : estate) :
  esem (sm := partial) P ev (copy_es ii R xs tys es) t = ok t' ->
  [/\ escs t' = escs t, emem t' = emem t &
      forall z, ~ Sv.In z (vars_l xs) ->
        Vm.get (sm := partial) (evm t') z = Vm.get (sm := partial) (evm t) z].
Proof using asm_op ep sip sm spp syscall_state wa.
elim: xs tys es t => [ | x xs ih] [ | ty tys] [ | e es] t /=; last first.
+ rewrite /copy_es /= -/(copy_es ii R xs tys es); case: ifP => _; last first.
  + by move=> /ih [h1 h2 h3]; split => // z hz; apply h3; SvD.fsetdec.
  rewrite /esem /= /sem_assgn; t_xrbindP => t1 v _ v' _ /write_varP [-> _ _] /ih [h1 h2 h3].
  split => // z hz; rewrite h3 /=; last by SvD.fsetdec.
  by rewrite Vm.setP_neq //; apply/eqP => ?; subst z; SvD.fsetdec.
all: by move=> [<-].
Qed.

End RENAME.

Lemma all2_vtype (xs : seq var_i) tys :
  all2 (fun (x : var_i) ty => vtype x == ty) xs tys -> [seq vtype (v_var x) | x <- xs] = tys.
Proof. by elim: xs tys => [ | x xs ih] [ | ty tys] //= /andP [/eqP -> /ih ->]. Qed.

Section CHECK.

Context {asm_op : Type} {asmop : asmOp asm_op}.

Lemma check_contractP (fd : ufundef) ci :
  check_contract fd = ok tt -> f_contract fd = Some ci ->
  [/\ [/\ [seq vtype (v_var x) | x <- f_iparams ci] = f_tyin fd,
          [seq vtype (v_var x) | x <- f_ires ci] = f_tyout fd &
          [seq vtype (v_var x) | x <- f_params fd] = f_tyin fd],
      uniq [seq v_var x | x <- f_params fd],
      uniq [seq v_var x | x <- f_iparams ci],
      uniq [seq v_var x | x <- f_ires ci],
      size (f_ires ci) = size (f_res fd),
      (forall a, List.In a (f_pre ci) -> Sv.Subset (read_eassert a.2) (vars_l (f_iparams ci))),
      (forall a, List.In a (f_post ci) -> Sv.Subset (read_eassert a.2) (contract_vars ci))
    & disjoint (contract_vars ci) (vars_fd fd)].
Proof.
move=> + hci; rewrite /check_contract hci; t_xrbindP.
have hread : forall X (l : seq assertion), Sv.subset (read_easserts [seq a.2 | a <- l]) X ->
  forall a, List.In a l -> Sv.Subset (read_eassert a.2) X.
+ move=> X; elim => [ | a l ih] //= /Sv.subset_spec; rewrite read_easserts_cons => hsub a' [<- | hin].
  + by clear -hsub; SvD.fsetdec.
  by apply: ih hin; apply/Sv.subset_spec; clear -hsub; SvD.fsetdec.
move=> /and5P [/all2_vtype -> /all2_vtype -> /all2_vtype -> -> /and5P [-> -> _ /eqP ->]].
move=> /and3P [/hread hpre /hread hpost ->].
by split.
Qed.

Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident) (p : _uprog).

(* The variables the pass treats as the variables of a function. *)
Definition c2a_X (fd : ufundef) := Sv.union (vars_fd fd) (oapp contract_vars Sv.empty fd.(f_contract)).

Lemma c2a_fdP (fd fd' : ufundef) :
  contracts_to_asserts_fd fresh_var_ident p fd = ok fd' ->
  exists acc body',
  [/\ c2a_c (c2a_i fresh_var_ident p (c2a_X fd)) Sv.empty (f_body fd) = ok (acc, body'),
      [/\ f_info fd' = f_info fd, f_contract fd' = f_contract fd, f_tyin fd' = f_tyin fd,
          f_params fd' = f_params fd, f_tyout fd' = f_tyout fd, f_res fd' = f_res fd
        & f_extra fd' = f_extra fd]
    & exists ii,
      f_body fd' =
        if f_contract fd is Some ci then
          copy_es ii (read_easserts [seq a.2 | a <- ci.(f_post)]) ci.(f_iparams) fd.(f_tyin)
            (map Plvar fd.(f_params))
          ++ assert_all ii (map assume_assertion
               (map (rename_assertion (rename_map ci.(f_iparams) fd.(f_params))) ci.(f_pre)))
          ++ body'
          ++ copy_es ii (Sv.inter (read_easserts [seq a.2 | a <- ci.(f_post)])
                          (vars_l (res_cast ci.(f_ires) fd.(f_res) fd.(f_tyout))))
               ci.(f_ires) fd.(f_tyout) (map Plvar fd.(f_res))
          ++ assert_all ii (map ensures_assertion
               (map (rename_assertion (rename_map ci.(f_ires)
                  (res_ren ci.(f_ires) fd.(f_res) fd.(f_tyout)))) ci.(f_post)))
        else body'].
Proof.
rewrite /contracts_to_asserts_fd; t_xrbindP => -[acc body'] hc hfd.
exists acc, body'; split => //.
+ by case hci: f_contract hfd => [ci | ] [<-]; split => //=; rewrite hci.
case hci: f_contract hfd => [ci | ] [<-] /=; last by exists dummy_instr_info.
by eexists; reflexivity.
Qed.

Context (p' : _uprog) (Hp : contracts_to_asserts_prog fresh_var_ident p = ok p').

Lemma c2a_prog_inv :
  [/\ map_cfprog (contracts_to_asserts_fd fresh_var_ident p) (p_funcs p) = ok (p_funcs p'),
      p_globs p' = p_globs p, p_extra p' = p_extra p
    & forall fn fd, get_fundef (p_funcs p) fn = Some fd -> check_contract fd = ok tt].
Proof using Hp.
move: Hp; rewrite /contracts_to_asserts_prog; t_xrbindP => _ hall funcs hfuncs <-; split => //.
move=> fn fd hfd.
have := allMP (get_fundef_in' hfd) hall.
by rewrite /add_funname /add_finfo /=; case: check_contract => [[] | ].
Qed.

(* The source uses no label of the assumptions, neither in its code nor in the
   preconditions of its contracts. *)
Lemma c2a_no_assume :
  no_assume_prog (pT := progUnit) p /\
  forall fn fd, get_fundef (p_funcs p) fn = Some fd -> no_assume_pre fd.
Proof using Hp.
move: Hp; rewrite /contracts_to_asserts_prog; t_xrbindP => /andP [hp hpre] _ _ _ _.
split => // fn fd /get_fundef_in'.
by elim: (p_funcs p) hpre => //= -[fn' fd'] l ih /andP [h1 h2] [[_ <-] // | /(ih h2)].
Qed.

Lemma c2a_get_fundef fn :
  if get_fundef (p_funcs p) fn is Some fd then
    exists2 fd', contracts_to_asserts_fd fresh_var_ident p fd = ok fd' & get_fundef (p_funcs p') fn = Some fd'
  else get_fundef (p_funcs p') fn = None.
Proof using Hp.
apply: get_map_cfprog_name_gen_aux.
by case: c2a_prog_inv => H _ _ _; exact H.
Qed.

End CHECK.

Section CONTRACT_SEM.

Context
  {asm_op syscall_state : Type} {ep : EstateParams syscall_state}
  {spp : SemPexprParams} {sip : SemInstrParams asm_op syscall_state}.

Lemma mapM_sem_assertP gd (s : estate) (l : seq assertion) :
  (exists vs, mapM (sem_assert (wa := withassert) gd s) l = ok vs) <->
  (forall a, List.In a l -> sem_eassert gd s a.2 = ok true).
Proof.
elim: l => [ | a l ih] /=; first by split => // _; exists [::].
rewrite /sem_assert /=; split.
+ move=> [vs]; t_xrbindP.
  move=> b hb hbt _ vs' hvs _ a' [<- | hin]; first by case: b hb hbt.
  by apply ih => //; exists vs'.
move=> h; have [vs hvs] := ih.2 (fun a' ha' => h a' (or_intror ha')).
move: hvs; rewrite /sem_assert /= => ->.
by rewrite (h a (or_introl erefl)) /=; eexists.
Qed.

Lemma sem_preE (P : uprog) fn fs fd ci :
  get_fundef (p_funcs P) fn = Some fd -> f_contract fd = Some ci ->
  sem_pre (wa := withassert) P fn fs = ok tt <->
  exists vargs Sp,
    [/\ mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) (fvals fs) = ok vargs,
        write_vars (wdb := true) (f_iparams ci) vargs (Estate (fscs fs) (fmem fs) Vm.init) = ok Sp
      & forall a, List.In a (f_pre ci) -> sem_eassert (p_globs P) Sp a.2 = ok true].
Proof.
rewrite /sem_pre /= => -> -> /=; split.
+ rewrite /dc_truncate_val /=; t_xrbindP => vargs hvargs Sp hSp vs hvs _.
  by exists vargs, Sp; split => //; apply mapM_sem_assertP; exists vs.
move=> [vargs [Sp [hvargs hSp hpre]]].
rewrite /dc_truncate_val /= hvargs /= hSp /=.
by have [vs ->] := (mapM_sem_assertP _ _ _).2 hpre.
Qed.

Lemma sem_postE (P : uprog) fn vs fr fd ci :
  get_fundef (p_funcs P) fn = Some fd -> f_contract fd = Some ci ->
  sem_post (wa := withassert) P fn vs fr = ok tt <->
  exists vargs Sp Sq,
    [/\ mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) vs = ok vargs,
        write_vars (wdb := true) (f_iparams ci) vargs (Estate (fscs fr) (fmem fr) Vm.init) = ok Sp,
        write_vars (wdb := true) (f_ires ci) (fvals fr) Sp = ok Sq
      & forall a, List.In a (f_post ci) -> sem_eassert (p_globs P) Sq a.2 = ok true].
Proof.
rewrite /sem_post /= => -> -> /=; split.
+ rewrite /dc_truncate_val /=; t_xrbindP => vargs hvargs Sp hSp Sq hSq vs' hvs _.
  by exists vargs, Sp, Sq; split => //; apply mapM_sem_assertP; exists vs'.
move=> [vargs [Sp [Sq [hvargs hSp hSq hpost]]]].
rewrite /dc_truncate_val /= hvargs /= hSp /= hSq /=.
by have [vs' ->] := (mapM_sem_assertP _ _ _).2 hpost.
Qed.

End CONTRACT_SEM.

Section TGT_SRC.

Context
  {asm_op syscall_state : Type} {ep : EstateParams syscall_state}
  {spp : SemPexprParams} {sip : SemInstrParams asm_op syscall_state}
  {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}.

(* The transformed program runs in keep mode: a failing assumption raises the
   event [inj (Assume l)]. Its assumptions hold: each one is a condition that
   the source checks elsewhere. *)
Context (inj : forall T, AssumeEvent T -> E T).

Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).
Context (p p' : prog) (ev : extra_val_t).
Hypothesis Hp : contracts_to_asserts_prog fresh_var_ident p = ok p'.

Notation wequiv_ts := (wequiv_rec (wa1 := withassert_nocontract) (wa2 := withassert)
  (keep1 := Some inj) (keep2 := None) p' p ev ev).

(* The target receives the arguments of the source, or their truncations; on
   the source side, the precondition of the callee holds. *)
Definition pre_ts (fn : funname) (ft fs : fstate) :=
  [/\ fscs ft = fscs fs, fmem ft = fmem fs &
      forall fd, get_fundef (p_funcs p) fn = Some fd ->
        mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) (fvals ft) =
        mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) (fvals fs) /\
        sem_pre (wa := withassert) p fn fs = ok tt].

Definition spec_ts : EquivSpec :=
  {| rpreF_ := fun fn1 fn2 ft fs => fn1 = fn2 /\ pre_ts fn1 ft fs
   ; rpostF_ := fun fn1 fn2 ft fs frt frs =>
       frt = frs /\ sem_post (wa := withassert) p fn1 (fvals fs) frs = ok tt |}.

Lemma eq_globs_ts : p_globs p' = p_globs p.
Proof using Hp. by case: (c2a_prog_inv Hp). Qed.

#[local] Lemma checker_st_eq_onP_ts : Checker_eq p' p checker_st_eq_on.
Proof using Hp. by apply checker_st_eq_onP; rewrite eq_globs_ts. Qed.

#[local] Lemma checker_a_st_eq_onP_ts : Checker_a_eq p' p checker_a_st_eq_on.
Proof using Hp. by apply checker_a_st_eq_onP; rewrite eq_globs_ts. Qed.

#[local] Hint Resolve checker_st_eq_onP_ts checker_a_st_eq_onP_ts : core.

(* After the copies before a call: when the variables [ys] passed evaluate, the
   arguments [es] of the source evaluate to values whose truncations they
   are. *)
Definition copied_ts Y es tyin (ys : seq var_i) (t s : estate) :=
  st_eq_on Y t s /\ forall vt, sem_pexprs (wdb := true) (p_globs p') t [seq Plvar y | y <- ys] = ok vt ->
    exists2 vs, sem_pexprs (wdb := true) (p_globs p) s es = ok vs &
      mapM2 ErrType truncate_val (map eval_atype tyin) vs = ok vt.

(* Moreover, after the check of the precondition, it holds in the source. *)
Definition checked_ts Y f es tyin (ys : seq var_i) (t s : estate) :=
  st_eq_on Y t s /\ forall vt, sem_pexprs (wdb := true) (p_globs p') t [seq Plvar y | y <- ys] = ok vt ->
    exists vs, [/\ sem_pexprs (wdb := true) (p_globs p) s es = ok vs,
      mapM2 ErrType truncate_val (map eval_atype tyin) vs = ok vt &
      sem_pre (wa := withassert) p f (mk_fstate vs s) = ok tt].

(* After a call, the postcondition of the callee, renamed, holds. *)
Definition called_ts Y (ci : fun_contract) ys ds (t s : estate) :=
  st_eq_on Y t s /\ forall a, List.In a (f_post ci) ->
    sem_eassert (p_globs p') t
      (rename_eassert (rename_map (f_iparams ci ++ f_ires ci) (ys ++ ds)) a.2) = ok true.

Lemma c2a_call_ts X Y ii lvs f es fd ci acc acc' c' :
  get_fundef (p_funcs p) f = Some fd -> f_contract fd = Some ci ->
  Sv.Subset (vars_I (MkI ii (Ccall lvs f es))) Y -> Sv.Subset Y X ->
  call_with_contract fresh_var_ident ii X acc lvs f es (f_tyin fd) ci = ok (acc', c') ->
  wequiv_ts spec_ts (st_eq_on Y) c' [:: MkI ii (Ccall lvs f es)] (st_eq_on Y).
Proof using Hp.
move=> hfd hci hsub hYX /call_with_contractP [acc1 [ys [c [ds [-> hargs htyds hds huds]]]]].
have [_ _ _ hchk] := c2a_prog_inv Hp.
have [[htyi htyo htyp] hup huip huir hsres hpre hpost hdisj] := check_contractP (hchk _ _ hfd) hci.
have hnpre : forall a, List.In a (f_pre ci) -> ~~ is_assume_label a.1.
+ have [_ /(_ _ _ hfd)] := c2a_no_assume Hp; rewrite /no_assume_pre hci.
  by elim: (f_pre ci) => //= a0 l ih /andP [h1 /ih h2] a [<- | /h2].
rewrite vars_I_call /vars_lvals in hsub.
have hesX : Sv.Subset (read_es es) X by SvD.fsetdec.
have hlvX : Sv.Subset (vrvs lvs) X by SvD.fsetdec.
have [hacc hwc /(_ hesX) hargsF] := call_argsP hargs.
have [htyys hbasic] := call_args_vtype hargs htyi.
rewrite -[[:: MkI ii (Ccall lvs f es)]]cat0s.
apply wequiv_cat with (copied_ts Y es (f_tyin fd) ys).
+ apply wequiv_basic_esem => // t s t1 hts hc.
  have [hs1 hm1 hf1 hv1] := call_args_ts hargs htyi hesX hc.
  exists s => //; case: (hts) => hts1 hts2 hts3; split.
  + split; [by rewrite hs1 | by rewrite hm1 | move=> z hz].
    by rewrite hf1; [exact: hts3 | left; SvD.fsetdec].
  move=> vt /hv1 [vs hvs htr]; exists vs => //.
  rewrite -hvs eq_globs_ts; apply: eq_on_sem_pexprs => //.
  by apply/eq_on_mode => z hz; symmetry; apply hts3; SvD.fsetdec.
rewrite -[[:: MkI ii (Ccall lvs f es)]]cat0s.
apply wequiv_cat with (checked_ts Y f es (f_tyin fd) ys).
+ apply wequiv_asserts_left_keep => // t s [hts hcp]; split.
  + move=> _ /List.in_map_iff [a0 [<- ha0]] _ /=.
    by move: (hnpre _ ha0) => /negPf ->.
  move=> hasserts; split => // vt hvt.
  have [vs hvs htr] := hcp vt hvt.
  exists vs; split => //.
  have htyvt : map type_of_val vt = [seq eval_atype (vtype (v_var x)) | x <- f_iparams ci].
  + by rewrite (truncate_types htr) -htyi -map_comp.
  have [Sp hSp] := write_vars_typed (Estate (escs s) (emem s) Vm.init) htyvt (mapM2_truncate_defined htr).
  apply (sem_preE _ hfd hci); exists vt, Sp; split => // a ha.
  have htyys' : [seq vtype (v_var y) | y <- ys] = [seq vtype (v_var x) | x <- f_iparams ci].
  + by rewrite htyys htyi.
  have htyvt' : map type_of_val vt = [seq eval_atype (vtype (v_var y)) | y <- ys].
  + rewrite htyvt; have := congr1 (map eval_atype) htyys'; rewrite -!map_comp => h.
    by symmetry; exact: h.
  have hF := forall2_zip_get (Q := vars_l (f_iparams ci)) htyys' hargsF (fun _ _ _ _ => erefl)
    (forall2_trunc (sem_pexprs_lvars hvt) htyvt').
  have hR0 : ren_on (Mvar.empty var) Sv.empty (evm t) (evm (Estate (escs s) (emem s) Vm.init)).
  + by move=> z; SvD.fsetdec.
  have hren := ren_on_write (spp := spp) (sip := sip) hR0 htyys' hSp hF.
  have := hasserts _ (List.in_map (rename_assertion (rename_map (f_iparams ci) ys)) _ _ ha).
  rewrite eq_globs_ts /= /rename_map (rename_eassertP _ _ hren) //.
  + by case: hts => _ -> _; have [_ ->] := write_vars_scs_mem hSp.
  by have := hpre _ ha; clear; SvD.fsetdec.
rewrite -[[:: MkI ii (Ccall lvs f es)]]cats0 -cat1s.
apply wequiv_cat with (called_ts Y ci ys ds).
+ apply: wkequiv_eq_pred => t0 s0 [hts hck].
  apply wequiv_call_wa with
    (Pf := fun fn1 fn2 fs1 fs2 => rpreF (eS := spec_ts) fn1 fn2 fs1 fs2 /\
       [/\ sem_pexprs (wdb := true) (p_globs p') t0 [seq Plvar y | y <- ys] = ok (fvals fs1),
           sem_pexprs (wdb := true) (p_globs p) s0 es = ok (fvals fs2) &
           mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) (fvals fs2) = ok (fvals fs1)])
    (Qf := rpostF (eS := spec_ts))
    (Rv := fun vt vs => [/\ sem_pexprs (wdb := true) (p_globs p') t0 [seq Plvar y | y <- ys] = ok vt,
        sem_pexprs (wdb := true) (p_globs p) s0 es = ok vs,
        mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) vs = ok vt &
        sem_pre (wa := withassert) p f (mk_fstate vs s0) = ok tt]).
  + by move=> _ _ vt [-> ->] hvt; have [vs [h1 h2 h3]] := hck vt hvt; exists vs.
  + by move=> s1 s2 vs1 vs2 [-> ->] [_ _ _ h4] _.
  + move=> s1 s2 vt vs [-> ->] [h1 h2 h3 h4]; split; last by split.
    split => //; split => //=; [by case: hts | by case: hts | ].
    move=> fd0; rewrite hfd => -[<-]; split => //.
    by rewrite h3 (mapM2_truncate_idem h3).
  + by move=> fs1 fs2 fr1 fr2 _ [_ ->].
  + by move=> fs1 fs2 [h _]; exact: (@wequiv_fun_rec _ _ _ _ _ _ _ _ _ _ p' p ev ev spec_ts ii ii f f _ _ h).
  move=> fs1 fs2 fr1 fr2 [_ [hvt hvs htr]] [<- hpo] t s t' [-> ->].
  rewrite /upd_estate /= eq_globs_ts => hw.
  have hst0 : st_eq_on Y (with_scs (with_mem t0 (fmem fr1)) (fscs fr1))
      (with_scs (with_mem s0 (fmem fr1)) (fscs fr1)) by case: hts => h1 h2 h3; split.
  have [s' hs' hst] := dests_write_ts hYX hds hst0 hw.
  exists s' => //; split => // a ha.
  have [vargs2 [Sp2 [Sq [hvargs2 hSp2 hSq hpostSq]]]] := (sem_postE _ _ hfd hci).1 hpo.
  move: hvargs2; rewrite htr => -[?]; subst vargs2.
  have hwd : write_vars (wdb := true) ds (fvals fr1) (with_scs (with_mem t0 (fmem fr1)) (fscs fr1)) = ok t'.
  + by rewrite (write_vars_lvals _ (p_globs p)).
  have htyys' : [seq vtype (v_var y) | y <- ys] = [seq vtype (v_var x) | x <- f_iparams ci].
  + by rewrite htyys htyi.
  have htyvt' : map type_of_val (fvals fs1) = [seq eval_atype (vtype (v_var y)) | y <- ys].
  + rewrite (truncate_types htr) -htyys -map_comp; apply: eq_map => y //.
  set rpost := read_easserts [seq a.2 | a <- f_post ci].
  have hfr : forall x y : var_i,
      Sv.In y X /\ (Sv.In x rpost -> ~ Sv.In y (vrvs lvs)) \/ ~ Sv.In y X /\ Sv.In y acc1 ->
      Sv.In x rpost -> Vm.get (sm := partial) (evm t') y = Vm.get (sm := partial) (evm t0) y.
  + move=> x y hxy hx; symmetry; apply: (write_vars_eq_ex hwd) => /sv_of_listP /vars_lP.
    by apply: (dests_not_in hds hlvX); case: hxy => [[? /(_ hx) ?] | ?]; [left | right].
  have hF1 := forall2_zip_get (Q := rpost) htyys' hargsF hfr (forall2_trunc (sem_pexprs_lvars hvt) htyvt').
  have hR0 : ren_on (Mvar.empty var) Sv.empty (evm t') (evm (Estate (fscs fr1) (fmem fr1) Vm.init)).
  + by move=> z; SvD.fsetdec.
  have hren1 := ren_on_write (spp := spp) (sip := sip) hR0 htyys' hSp2 hF1.
  have hT : List.Forall2 (fun _ _ : var_i => True) (f_ires ci) ds.
  + by elim: (f_ires ci) (ds) htyds => [ | x xs ih] [ | d ds'] //= [_ /ih h]; constructor.
  have hF2 := forall2_zip_get (Q := vars_l (f_ires ci)) (vt0 := evm t') (vt := evm t') htyds hT
    (fun _ _ _ _ => erefl) (write_vars_get_uniq (spp := spp) huds hwd).
  have hren2 := ren_on_write (spp := spp) (sip := sip) hren1 htyds hSq hF2.
  have hrp : Sv.Subset (read_eassert a.2) rpost.
  + rewrite /rpost; elim: (f_post ci) ha => //= a0 l ih [<- | /ih]; rewrite read_easserts_cons; SvD.fsetdec.
  rewrite eq_globs_ts rename_map_cat; last by rewrite -(size_map (fun x : var_i => vtype x)) -htyys' size_map.
  rewrite /rename_map (rename_eassertP _ _ hren2); first exact: hpostSq ha.
  + have [_ ->] := write_vars_scs_mem hwd; have [_ ->] := write_vars_scs_mem hSq.
    by have [_ ->] := write_vars_scs_mem hSp2.
  by have := hpost _ ha; rewrite /contract_vars; clear -hrp; SvD.fsetdec.
apply wequiv_asserts_left_keep => // t s [hts hpo]; split => // a.
by move=> /List.in_map_iff [a1 [<- /List.in_map_iff [a0 [<- ha0]]]] _ _; exact: hpo.
Qed.

Lemma c2a_call_nc_ts Y ii lvs f es fd :
  get_fundef (p_funcs p) f = Some fd -> f_contract fd = None ->
  Sv.Subset (vars_I (MkI ii (Ccall lvs f es))) Y ->
  wequiv_ts spec_ts (st_eq_on Y) [:: MkI ii (Ccall lvs f es)] [:: MkI ii (Ccall lvs f es)] (st_eq_on Y).
Proof using Hp.
move=> hfd hci; rewrite vars_I_call /vars_lvals => hsub.
have hpre : forall vs (s : estate), sem_pre (wa := withassert) p f (mk_fstate vs s) = ok tt.
+ by move=> vs s; rewrite /sem_pre /= hfd hci.
apply wequiv_call_wa with (Pf := rpreF (eS := spec_ts)) (Qf := rpostF (eS := spec_ts)) (Rv := eq).
+ rewrite eq_globs_ts; apply read_es_st_eq_on; clear -hsub; SvD.fsetdec.
+ by move=> *; apply hpre.
+ move=> t s vs _ [h1 h2 _] <-; split => //; split => //= fd0 hfd0; split => //; exact: hpre.
+ by move=> > _ [_ ->].
+ exact: (@wequiv_fun_rec _ _ _ _ _ _ _ _ _ _ p' p ev ev spec_ts ii ii f f).
move=> fs1 fs2 fr1 fr2 _ [<- _]; rewrite /upd_estate eq_globs_ts => t s t' [h1 h2 h3] hw.
have hrd : Sv.Subset (read_rvs lvs) Y by clear -hsub; SvD.fsetdec.
have [|s' hs' hst] := write_lvals_st_eq_on hrd (i1 := with_scs (with_mem t (fmem fr1)) (fscs fr1)) (i2 := with_scs (with_mem s (fmem fr1)) (fscs fr1)) _ hw.
+ by split.
exists s' => //; apply: st_rel_weaken hst => ??; apply eq_onI; clear; SvD.fsetdec.
Qed.

(* The code of the source has no assumption: its assertions fail with an
   error in keep mode too. *)
Let Pi_ts (i : instr) :=
  forall X Y acc acc' c', Sv.Subset (vars_I i) Y -> Sv.Subset Y X -> no_assume_i i ->
  c2a_i fresh_var_ident p X acc i = ok (acc', c') ->
  wequiv_ts spec_ts (st_eq_on Y) c' [:: i] (st_eq_on Y).

Let Pr_ts (ir : instr_r) := forall ii, Pi_ts (MkI ii ir).

Let Pc_ts (c : cmd) :=
  forall X Y acc acc' c', Sv.Subset (vars_c c) Y -> Sv.Subset Y X -> no_assume_c c ->
  c2a_c (c2a_i fresh_var_ident p X) acc c = ok (acc', c') ->
  wequiv_ts spec_ts (st_eq_on Y) c' c (st_eq_on Y).

Lemma c2a_body_ts : forall c, Pc_ts c.
Proof using Hp.
apply (cmd_rect (Pr := Pr_ts) (Pi := Pi_ts) (Pc := Pc_ts)).
+ done.
+ by move=> X Y acc acc' c' _ _ _ [_ <-]; apply wequiv_nil.
+ move=> i c Hi Hc X Y acc acc' c' hsub hYX /andP [hni hnc] /=.
  t_xrbindP => -[acc1 ci] hci -[acc2 cc] hcc _ <-.
  rewrite vars_c_cons in hsub.
  rewrite -cat1s; apply wequiv_cat with (st_eq_on Y).
  + by apply: (Hi _ _ _ _ _ _ hYX hni hci); clear -hsub; SvD.fsetdec.
  by apply: (Hc _ _ _ _ _ _ hYX hnc hcc); clear -hsub; SvD.fsetdec.
{ move=> x tg ty e ii X Y acc acc' c' hsub _ _ [_ <-].
  rewrite vars_I_assgn /vars_lval in hsub.
  apply wequiv_assgn_rel_eq with checker_st_eq_on Y => //.
  all: by split; try done; rewrite /read_es /read_rvs /=; clear -hsub; SvD.fsetdec. }
{ move=> xs tg o es ii X Y acc acc' c' hsub _ _ [_ <-].
  rewrite vars_I_opn /vars_lvals in hsub.
  apply wequiv_opn_rel_eq with checker_st_eq_on Y => //.
  all: by split; try done; clear -hsub; SvD.fsetdec. }
{ move=> xs o es ii X Y acc acc' c' hsub _ _ [_ <-].
  rewrite vars_I_syscall /vars_lvals in hsub.
  apply wequiv_syscall_rel_eq_core with (ce := checker_st_eq_on) (d := Y) (de := Y).
  + exact: checker_st_eq_onP_ts.
  1,2: by split; try done; clear -hsub; SvD.fsetdec.
  exact: wrequiv_eq. }
{ move=> a ii X Y acc acc' c' hsub _ /= hna [_ <-].
  rewrite vars_I_assert in hsub.
  apply wequiv_assert_label; first by move=> _.
  move=> _; split => // t s hts h.
  split => //; case: hts => _ h2 h3; rewrite -h; rewrite eq_globs_ts.
  by apply: eq_on_sem_eassert => //; apply: eq_onI hsub _ => z hz; symmetry; apply h3. }
{ move=> e c1 c2 Hc1 Hc2 ii X Y acc acc' c' hsub hYX /= /andP [hn1 hn2].
  t_xrbindP => -[acc1 c1'] hc1 -[acc2 c2'] hc2 _ <-.
  rewrite vars_I_if in hsub.
  apply wequiv_if_rel_eq with checker_st_eq_on Y Y Y => //.
  + by split; try done; clear -hsub; SvD.fsetdec.
  + by apply: (Hc1 _ _ _ _ _ _ hYX hn1 hc1); clear -hsub; SvD.fsetdec.
  by apply: (Hc2 _ _ _ _ _ _ hYX hn2 hc2); clear -hsub; SvD.fsetdec. }
{ move=> v dir lo hi c Hc ii X Y acc acc' c' hsub hYX /= hn.
  t_xrbindP => -[acc1 c1'] hc _ <-.
  rewrite vars_I_for in hsub.
  apply wequiv_for_rel_eq with checker_st_eq_on Y Y => //.
  + by split => //; rewrite /read_es /= read_eE; clear -hsub; SvD.fsetdec.
  + by split; try done; clear -hsub; SvD.fsetdec.
  by apply: (Hc _ _ _ _ _ _ hYX hn hc); clear -hsub; SvD.fsetdec. }
{ move=> a c e info c2 Hc Hc2 ii X Y acc acc' c'' hsub hYX /= /andP [hn1 hn2].
  t_xrbindP => -[acc1 c1'] hc -[acc2 c2'] hc2 _ <-.
  rewrite vars_I_while in hsub.
  apply wequiv_while_rel_eq with checker_st_eq_on Y => //.
  + by split; try done; clear -hsub; SvD.fsetdec.
  + by apply: (Hc _ _ _ _ _ _ hYX hn1 hc); clear -hsub; SvD.fsetdec.
  by apply: (Hc2 _ _ _ _ _ _ hYX hn2 hc2); clear -hsub; SvD.fsetdec. }
move=> xs f es ii X Y acc acc' c' hsub hYX _ /=.
case hfd: get_fundef => [fd | //]; case hci: f_contract => [ci | ].
+ exact: c2a_call_ts hfd hci hsub hYX.
by move=> [_ <-]; apply: c2a_call_nc_ts hfd hci hsub.
Qed.

Lemma c2a_init_ts fn (fd fd' : ufundef) ft fs s :
  contracts_to_asserts_fd fresh_var_ident p fd = ok fd' ->
  get_fundef (p_funcs p) fn = Some fd -> pre_ts fn ft fs ->
  initialize_funcall p' ev fd' ft = ok s -> initialize_funcall p ev fd fs = ok s.
Proof using Hp.
move=> /c2a_fdP [_ [_ [_ [_ _ htyin hparams _ _ hextra] _]]] hfd [hscs hmem /(_ _ hfd) [htr _]].
rewrite /initialize_funcall htyin hparams hextra /estate0 hscs hmem /dc_truncate_val /= htr.
by [].
Qed.

Lemma finalize_eq_on (fd1 fd2 : ufundef) (t s : estate) fr :
  f_tyout fd1 = f_tyout fd2 -> f_res fd1 = f_res fd2 ->
  st_eq_on (vars_l (f_res fd1)) t s ->
  finalize_funcall fd1 t = ok fr -> finalize_funcall fd2 s = ok fr.
Proof.
move=> htyo hres [h1 h2 h3]; rewrite /finalize_funcall -htyo -hres; t_xrbindP => vs hvs vs' htr <-.
have -> : get_var_is (wdb := ~~ direct_call) (evm s) (f_res fd1) = ok vs.
+ rewrite -hvs; elim: (f_res fd1) h3 => //= x xs ih h3.
  rewrite ih; last by move=> z hz; apply h3; rewrite /=; clear -hz; SvD.fsetdec.
  have hx : Vm.get (sm := partial) (evm s) x = Vm.get (sm := partial) (evm t) x.
  + by apply Vm.get_eq_mode => //; symmetry; apply h3; rewrite /=; clear; SvD.fsetdec.
  by rewrite /get_var hx.
by rewrite /= htr h1 h2.
Qed.

Lemma c2a_fun_ts fn :
  wiequiv_f (wa1 := withassert_nocontract) (wa2 := withassert) (keep1 := Some inj) (keep2 := None)
    p' p ev ev (rpreF (eS := spec_ts)) fn fn (rpostF (eS := spec_ts)).
Proof using Hp.
apply wequiv_fun_ind_wa => {}fn _ ft fs [<- hpre] fd' hfd'.
move: (c2a_get_fundef Hp fn); case hfd: get_fundef => [fd | ]; last by rewrite hfd'.
move=> [fd'_ hc2a]; rewrite hfd' => -[?]; subst fd'_.
exists fd => // _.
have [_ _ /(_ _ hfd) [_ hpre_s]] := hpre.
split => // s hinit; exists s; first exact: c2a_init_ts hc2a hfd hpre hinit.
have [acc [body' [hbody [_ hcontr htyin hparams htyout hres hextra] [ii hb]]]] := c2a_fdP hc2a.
have [_ _ _ hchk] := c2a_prog_inv Hp.
have hna : no_assume_c (f_body fd).
+ have [hp _] := c2a_no_assume Hp; move: hp (get_fundef_in' hfd); rewrite /no_assume_prog.
  by elim: (p_funcs p) => //= -[fn' fd'0] l ih /andP [h1 h2] [[_ <-] // | /(ih h2)].
move: hb hbody hcontr; rewrite /c2a_X; case hci: (f_contract fd) => [ci | ] /= hb hbody hcontr; last first.
+ exists (st_eq_on (vars_fd (pT := progUnit) fd)), (st_eq_on (vars_fd (pT := progUnit) fd)); split => //.
  + rewrite hb; apply: (c2a_body_ts _ _ hna hbody); rewrite /vars_fd; clear; SvD.fsetdec.
  + move=> t s0 fr hts hf; exists fr; last by split => //; rewrite /sem_post /= hfd hci.
    have hfin := finalize_eq_on htyout hres; apply: hfin hf; rewrite hres.
    by apply: st_rel_weaken hts => ??; apply eq_onI; rewrite /vars_fd; clear; SvD.fsetdec.
  by move=> ?? [].
have [[htyi htyo htyp] hup huip huir hsres hpreC hpostC hdisj] := check_contractP (hchk _ _ hfd) hci.
have [vargs [Sp [hvargs hSp hpreSp]]] := (sem_preE _ hfd hci).1 hpre_s.
have [_ _ /(_ _ hfd) [htr _]] := hpre.
move: hinit; rewrite /initialize_funcall htyin hparams /dc_truncate_val /= htr hvargs /= => hinit.
have hdz : forall z, Sv.In z (contract_vars ci) -> ~ Sv.In z (vars_fd (pT := progUnit) fd) by apply/disjointP.
set rpost := read_easserts [seq a.2 | a <- f_post ci].
set R1 := Sv.inter (vars_l (f_iparams ci)) rpost.
have htyv : map type_of_val vargs = [seq eval_atype (vtype (v_var x)) | x <- f_iparams ci].
+ by rewrite (truncate_types hvargs) -htyi -map_comp.
exists (fun t s' => t = s /\ s' = s),
  (fun t s' => st_eq_on (vars_fd (pT := progUnit) fd) t s' /\
     forall fr, finalize_funcall fd' t = ok fr -> sem_post (wa := withassert) p fn (fvals fs) fr = ok tt).
split => //; last by move=> ?? [].
2: { move=> t s0 fr [hts hpo] hf; exists fr; last by split => //; apply hpo.
     have hfin := finalize_eq_on htyout hres; apply: hfin hf; rewrite hres.
     by apply: st_rel_weaken hts => ??; apply eq_onI; rewrite /vars_fd; clear; SvD.fsetdec. }
rewrite hb -[f_body fd]cat0s catA.
apply wequiv_cat with (fun t s' => st_eq_on (vars_fd (pT := progUnit) fd) t s' /\ evm t =[R1] evm Sp).
+ rewrite -[[::]]cat0s.
  apply wequiv_cat with (fun t s' => (st_eq_on (vars_fd (pT := progUnit) fd) t s' /\ evm t =[R1] evm Sp) /\
    forall a, List.In a (f_pre ci) ->
      sem_eassert (p_globs p') t (rename_eassert (rename_map (f_iparams ci) (f_params fd)) a.2) = ok true).
  2: { apply wequiv_asserts_left_keep => // t s0 [hR hpre']; split => //.
       by move=> _ /List.in_map_iff [a [<- /List.in_map_iff [a0 [<- ha]]]] _ _ /=; exact: hpre'. }
  apply wequiv_basic_esem.
  + by rewrite /copy_es; elim: [seq _ <- _ | _].
  move=> t s0 t1 [-> ->] hcp.
  have hdis : forall x, Sv.In x (vars_l (f_iparams ci)) -> ~ Sv.In x (read_es [seq Plvar i | i <- f_params fd]).
  + move=> x hx; rewrite vars_l_read_es => hx'.
    apply: (hdz x); rewrite /contract_vars /vars_fd; clear -hx hx'; SvD.fsetdec.
  have htyp' : map type_of_val vargs = [seq eval_atype (vtype (v_var x)) | x <- f_params fd].
  + by rewrite (truncate_types hvargs) -htyp -map_comp.
  have hrd : sem_pexprs (wdb := true) (p_globs p') s [seq Plvar i | i <- f_params fd] = ok vargs.
  + apply: write_vars_read hup _ (mapM2_truncate_defined hvargs) hinit.
    by rewrite (mapM2_truncate_val_has_type hvargs) -htyp -map_comp.
  have [t1' hcp' [hs1 hm1 hf1 hsel]] := copy_es_sel (P := p') (wa := withassert_nocontract) ev ii rpost huip hdis htyi hrd (mapM2_truncate_idem hvargs).
  move: hcp'; rewrite hcp => -[?]; subst t1'.
  exists s => //; split; first split.
  + split; [by rewrite hs1 | by rewrite hm1 | move=> z hz].
    rewrite hf1 // => hz'; apply: (hdz z) hz; rewrite /contract_vars; SvD.fsetdec.
  + move=> z hz; rewrite /R1 in hz.
    apply: (forall2_eq_on hsel (write_vars_get (spp := spp) huip htyv hSp)); SvD.fsetdec.
  have hparams_s := write_vars_get (spp := spp) hup htyp' hinit.
  have hpar' : List.Forall2 (fun (y : var_i) v =>
      Vm.get (sm := partial) (evm s) y = vm_truncate_val (eval_atype (vtype y)) v) (f_params fd) vargs.
  + by move: hparams_s htyp'; elim => //= y v ys vs hy _ ih [hv /ih h]; constructor => //; rewrite hy vm_truncate_val_eq.
  have htypi : [seq vtype (v_var y) | y <- f_params fd] = [seq vtype (v_var x) | x <- f_iparams ci].
  + by rewrite htyp htyi.
  have hP : List.Forall2 (fun _ y : var_i => Sv.In y (vars_l (f_params fd))) (f_iparams ci) (f_params fd).
  + elim: (f_iparams ci) (f_params fd) htypi => [ | x xs ih] [ | y ys] //= [_ /ih h].
    constructor; first by SvD.fsetdec.
    by apply: List.Forall2_impl h => ? ? ?; SvD.fsetdec.
  have hF := forall2_zip_get (Q := vars_l (f_iparams ci)) (vt0 := evm s) (vt := evm t1) htypi hP
    (fun x y hy _ => hf1 y (fun h => hdz y ltac:(rewrite /contract_vars; SvD.fsetdec) ltac:(rewrite /vars_fd; SvD.fsetdec))) hpar'.
  have hR0 : ren_on (Mvar.empty var) Sv.empty (evm t1) (evm (Estate (fscs fs) (fmem fs) Vm.init)).
  + by move=> z; SvD.fsetdec.
  have hren := ren_on_write (spp := spp) (sip := sip) hR0 htypi hSp hF.
  move=> a ha; rewrite eq_globs_ts /rename_map (rename_eassertP _ _ hren); first exact: hpreSp ha.
  + rewrite hm1; have [_ ->] := write_vars_scs_mem hinit; have [_ ->] := write_vars_scs_mem hSp.
    by case: hpre => _ hm _; rewrite /estate0 /= hm.
  by have := hpreC _ ha; SvD.fsetdec.
rewrite -[f_body fd]cats0.
apply wequiv_cat with (fun t s' => st_eq_on (vars_fd (pT := progUnit) fd) t s' /\ evm t =[R1] evm Sp).
+ have hb' := c2a_body_ts (c := f_body fd) (X := Sv.union (vars_fd (pT := progUnit) fd) (contract_vars ci)) (Y := vars_fd (pT := progUnit) fd) ltac:(rewrite /vars_fd; clear; SvD.fsetdec) ltac:(clear; SvD.fsetdec) hna hbody.
  have hwr := c2a_write hbody.
  apply: wkequiv_eq_pred => t0 s0 [h0 hIP].
  have := wequiv_write1 hb' (s1_ := t0).
  move=> h; eapply wkequiv_weaken; last exact h.
  1,2: by [].
  + by move=> ?? [-> ->].
  move=> _ _ o1 o2 _ [hex hst]; split => // z hz.
  rewrite -hIP // hex //.
  move=> /hwr [hw | hX].
  + by apply: (hdz z); rewrite /contract_vars /vars_fd /vars_c; move: hz; rewrite /R1; clear -hw; SvD.fsetdec.
  by apply: hX; move: hz; rewrite /contract_vars /R1; clear; SvD.fsetdec.
set C := Sv.inter (read_easserts [seq a.2 | a <- f_post ci]) (vars_l (res_cast (f_ires ci) (f_res fd) (f_tyout fd))).
set rr := res_ren (f_ires ci) (f_res fd) (f_tyout fd).
rewrite -[[::]]cat0s.
apply wequiv_cat with (fun t s' => st_eq_on (vars_fd (pT := progUnit) fd) t s' /\
  forall fr, finalize_funcall fd' t = ok fr -> exists Sq,
    [/\ exists2 Sp', write_vars (wdb := true) (f_iparams ci) vargs (Estate (fscs fr) (fmem fr) Vm.init) = ok Sp' &
          write_vars (wdb := true) (f_ires ci) (fvals fr) Sp' = ok Sq,
        emem t = emem Sq &
        forall a, List.In a (f_post ci) ->
          sem_eassert (p_globs p') t (rename_eassert (rename_map (f_ires ci) rr) a.2) =
          sem_eassert (p_globs p) Sq a.2]).
+ apply wequiv_basic_esem; first by rewrite /copy_es; elim: [seq _ <- _ | _].
  move=> t s0 t' [hts hIP] hcp; exists s0 => //.
  have [hs' hm' hf'] := copy_es_frame hcp.
  have hfdz : forall z, Sv.In z (vars_fd (pT := progUnit) fd) ->
      Vm.get (sm := partial) (evm t') z = Vm.get (sm := partial) (evm t) z.
  + move=> z hz; apply: hf' => hz'; apply: (hdz z) hz; rewrite /contract_vars; SvD.fsetdec.
  split.
  + case: hts => h1 h2 h3; split; [by rewrite hs' | by rewrite hm' | move=> z hz].
    by rewrite hfdz //; apply h3.
  move=> fr hf.
  move: (hf); rewrite /finalize_funcall hres htyout; t_xrbindP => vs hvs vr htrr hfr; subst fr => /=.
  move: htrr; rewrite /dc_truncate_val /= => htrr.
  have hvst' : sem_pexprs (wdb := true) (p_globs p') t' [seq Plvar y | y <- f_res fd] = ok vs by rewrite sem_pexprs_get_var.
  have hvst : sem_pexprs (wdb := true) (p_globs p') t [seq Plvar y | y <- f_res fd] = ok vs.
  + rewrite -hvst'; apply: eq_on_sem_pexprs => // z; rewrite vars_l_read_es => hz.
    by rewrite hfdz //; rewrite /vars_fd; SvD.fsetdec.
  have hdisr : forall x, Sv.In x (vars_l (f_ires ci)) -> ~ Sv.In x (read_es [seq Plvar i | i <- f_res fd]).
  + move=> x hx; rewrite vars_l_read_es => hx'.
    apply: (hdz x); rewrite /contract_vars /vars_fd; clear -hx hx'; SvD.fsetdec.
  have [t'' hc'' [_ _ _ hsel]] := copy_es_sel (P := p') (wa := withassert_nocontract) ev ii C huir hdisr htyo hvst htrr.
  move: hc''; rewrite hcp => -[?]; subst t''.
  have htyvr : map type_of_val vr = [seq eval_atype (vtype (v_var x)) | x <- f_ires ci].
  + by rewrite (truncate_types htrr) -htyo -map_comp.
  have [Sp' hSp'] := write_vars_typed (Estate (escs t') (emem t') Vm.init) htyv (mapM2_truncate_defined hvargs).
  have [Sq hSq] := write_vars_typed Sp' htyvr (mapM2_truncate_defined htrr).
  exists Sq; split; first by exists Sp'.
  + by have [_ ->] := write_vars_scs_mem hSq; have [_ ->] := write_vars_scs_mem hSp'.
  have [_ _ hfc] := copy_es_frame hcp.
  have hR1 : ren_on (Mvar.empty var) (Sv.diff R1 (vars_l (f_ires ci))) (evm t') (evm Sp').
  + apply: ren_on_empty => z hz; rewrite hfc; last by SvD.fsetdec.
    rewrite hIP; last by SvD.fsetdec.
    have := write_vars_eq_on2 (Z := Sv.empty) hSp hSp' (fun z (h : Sv.In z Sv.empty) => ltac:(SvD.fsetdec)).
    by move=> h; apply h; move: hz; rewrite /R1; SvD.fsetdec.
  have hsubC : Sv.Subset (Sv.inter rpost (vars_l (res_cast (f_ires ci) (f_res fd) (f_tyout fd)))) C.
  + by rewrite /C /rpost; SvD.fsetdec.
  have hF := exit_vals (spp := spp) (sip := sip) (wa := withassert) (sm := partial) (ep := ep) htyo (sem_pexprs_lvars hvst') htrr hsel hsubC.
  have hren := ren_on_write (spp := spp) (sip := sip) hR1 (res_ren_vtype hsres htyo) hSq hF.
  move=> a ha; rewrite eq_globs_ts /rename_map (rename_eassertP _ _ hren) //.
  + by have [_ ->] := write_vars_scs_mem hSq; have [_ ->] := write_vars_scs_mem hSp'.
  have hrp : Sv.Subset (read_eassert a.2) rpost.
  + rewrite /rpost; elim: (f_post ci) ha => //= a0 l ih [<- | /ih]; rewrite read_easserts_cons; SvD.fsetdec.
  by have := hpostC _ ha; rewrite /R1 /contract_vars; clear -hrp; SvD.fsetdec.
apply wequiv_asserts_left_keep => // t s0 [hts hR]; split.
+ by move=> _ /List.in_map_iff [a [<- _]].
move=> hasserts; split => // fr hf.
have [Sq [[Sp' hSp' hSq] hm heq]] := hR fr hf.
apply (sem_postE (fvals fs) fr hfd hci); exists vargs, Sp', Sq; split => // a ha.
rewrite -heq //.
exact: (hasserts _ (List.in_map ensures_assertion _ _ (List.in_map (rename_assertion (rename_map (f_ires ci) rr)) _ _ ha))).
Qed.


(* The transformed program, its contracts not evaluated and in keep mode,
   behaves as the source, its contracts evaluated, on the arguments on which
   the precondition of the source holds: the assumption of the precondition
   at the entry of the function holds. *)
Lemma c2a_tgt_src fn :
  wiequiv_f (wa1 := withassert_nocontract) (wa2 := withassert) (keep1 := Some inj) (keep2 := None)
    p' p ev ev
    (fun fn1 fn2 ft fs => rpreF (eS := eq_spec) fn1 fn2 ft fs /\ sem_pre (wa := withassert) p fn2 fs = ok tt)
    fn fn (rpostF (eS := eq_spec)).
Proof using Hp.
move=> fs _ [[_ <-] hpre].
have h : rpreF (eS := spec_ts) fn fn fs fs by split => //; split => // ? _; split.
have := c2a_fun_ts h.
by apply xrutt_facts.xrutt_weaken => // > [].
Qed.

End TGT_SRC.

Section SRC_TGT.
Context
  {asm_op syscall_state : Type} {ep : EstateParams syscall_state}
  {spp : SemPexprParams} {sip : SemInstrParams asm_op syscall_state}
  {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}.
Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).
Context (p p' : prog) (ev : extra_val_t).
Hypothesis Hp : contracts_to_asserts_prog fresh_var_ident p = ok p'.
Section FUN_RULE.
Context (spec : EquivSpec).
Definition fun_hyp_st fn1 fn2 :=
  forall fs1 fs2, rpreF (eS := spec) fn1 fn2 fs1 fs2 ->
  forall fd1, get_fundef (p_funcs p) fn1 = Some fd1 ->
  exists2 fd2, get_fundef (p_funcs p') fn2 = Some fd2 &
  sem_pre (wa := withassert) p fn1 fs1 = ok tt ->
  forall s11, initialize_funcall p ev fd1 fs1 = ok s11 ->
  exists2 s21, initialize_funcall p' ev fd2 fs2 = ok s21 &
  exists (P Q : rel_c) (tbody epilogue : cmd),
    [/\ P s11 s21, f_body fd2 = tbody ++ epilogue,
        wequiv_rec (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev spec P (f_body fd1) tbody Q &
        forall s1 s2 fr1, Q s1 s2 -> finalize_funcall fd1 s1 = ok fr1 ->
          sem_post (wa := withassert) p fn1 (fvals fs1) fr1 = ok tt ->
          exists2 s2', esem (wa := withassert_nocontract) p' ev epilogue s2 = ok s2' &
          exists2 fr2, finalize_funcall fd2 s2' = ok fr2 & rpostF (eS := spec) fn1 fn2 fs1 fs2 fr1 fr2].
Lemma fun_body_st fn1 fn2 :
  fun_hyp_st fn1 fn2 ->
  wequiv_f_body (wa1 := withassert) (wa2 := withassert_nocontract) (rE0 := relEvent_recCall spec)
    p p' ev ev rpreF fn1 fn2 rpostF.
Proof.
move=> hf; rewrite /wequiv_f_body /isem_fun_body.
apply wkequiv_ioP => fs1 fs2 hPf.
have {}hf := hf _ _ hPf.
apply wkequiv_read with (fun fd1 fd2 => get_fundef (p_funcs p) fn1 = Some fd1 /\ get_fundef (p_funcs p') fn2 = Some fd2).
+ rewrite /kget_fundef => ??.
  case: get_fundef hf => /= [fd1 | ].
  + by move=> /(_ _ erefl) [fd2] -> _ _; apply xrutt.xrutt_Ret.
  move=> _ _; apply xrutt.xrutt_CutL.
  by rewrite /core_logics.errcutoff /is_error /Subevent.subevent /CategoryOps.resum /fromErr mid12.
move=> fd1 fd2 [+ hfd2].
move=> {}/hf [fd2']; rewrite hfd2 => -[?] hf; subst fd2'.
apply wkequiv_read with (fun _ _ => sem_pre (wa := withassert) p fn1 fs1 = ok tt).
+ by apply wkequiv_iresult => ?? [] [-> ->] h; exists tt.
move=> _ _ /hf {}hf _ _ [-> ->].
apply xrutt_facts.xrutt_bind with (fun s1 s2 =>
   [/\ initialize_funcall p ev fd1 fs1 = ok s1 & initialize_funcall p' ev fd2 fs2 = ok s2]).
+ apply (wkequiv_iresult (P := eq_init fs1 fs2)) => //.
  by move=> ?? s1 [-> ->] /[dup] hinit1 /hf [s2] hinit2 _; exists s2.
move=> s1 s2 [hs1 hs2].
have [s2_ ] := hf s1 hs1; rewrite hs2 => -[?] [P [Q [tbody [epi [hP hbody hwb hepi]]]]]; subst s2_.
rewrite hbody isem_cmd_cat !Monad.bind_bind.
apply xrutt_facts.xrutt_bind with Q; first by apply hwb.
move=> s1' s2' hQ.
case hfin: (finalize_funcall fd1 s1') => [fr1 | e1]; last first.
- rewrite /= bind_throw; apply xrutt.xrutt_CutL => //.
  by rewrite /core_logics.errcutoff /is_error /Subevent.subevent /CategoryOps.resum /fromErr mid12.
rewrite /= Eqit.bind_ret_l /isem_post.
case hpo: (sem_post (wa := withassert) p fn1 (fvals fs1) fr1) => [[] | e1]; last first.
- rewrite /= bind_throw; apply xrutt.xrutt_CutL => //.
  by rewrite /core_logics.errcutoff /is_error /Subevent.subevent /CategoryOps.resum /fromErr mid12.
have [s2'' hepi' [fr2 hfin2 hR]] := hepi _ _ _ hQ hfin hpo.
rewrite /= Eqit.bind_ret_l (esem_i_bodyP hepi') /= Eqit.bind_ret_l hfin2 /= Eqit.bind_ret_l /sem_post /= Eqit.bind_ret_l.
by apply xrutt.xrutt_Ret.
Qed.
Lemma fun_ind_st :
  (forall fn1 fn2, fun_hyp_st fn1 fn2) ->
  forall fn1 fn2,
  wiequiv_f (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev
    (rpreF (eS := spec)) fn1 fn2 (rpostF (eS := spec)).
Proof.
move=> hbody fn1 fn2 fs1 fs2 hpre.
apply xrutt_facts.interp_mrec_xrutt with (RPreInv := (@RPreD _ _ _ _ spec)) (RPostInv := (@RPostD _ _ _ _ spec)).
+ move=> _ _ [ii1 fn1' fs1'] [ii2 fn2' fs2'] hpre'.
  have := fun_body_st (hbody fn1' fn2') hpre'.
  apply xrutt_facts.xrutt_weaken => //.
  + by move=> A e1; rewrite <- core_logics.errcutoff_conv; auto.
  + move=> T1 T2 e1 e2; rewrite /EPreRel core_logics.sum_prerelP.
    case: e1 e2 => [ [???] | ?] [ [???] | ?] //=.
    + by case : mfun1.
    + by case : mfun1.
    by case: mfun1 => // ?; case: mfun1.
  move=> T1 T2 e1 t1 e2 t2; rewrite /EPostRel core_logics.sum_postrelP.
  case: e1 t1 e2 t2 => [ [???] | ?] ? [ [???] | ?] ? //=.
  by case: mfun1 => // ?; case: mfun1.
have := fun_body_st (hbody fn1 fn2) hpre.
apply xrutt_facts.xrutt_weaken => //.
+ by move=> A e1; rewrite <- core_logics.errcutoff_conv; auto.
+ move=> T1 T2 e1 e2; rewrite /EPreRel core_logics.sum_prerelP.
  case: e1 e2 => [ [???] | ?] [ [???] | ?] //=.
  + by case : mfun1.
  + by case : mfun1.
  by case: mfun1 => // ?; case: mfun1.
move=> T1 T2 e1 t1 e2 t2; rewrite /EPostRel core_logics.sum_postrelP.
case: e1 t1 e2 t2 => [ [???] | ?] ? [ [???] | ?] ? //=.
by case: mfun1 => // ?; case: mfun1.
Qed.

End FUN_RULE.
Definition pre_st (fn : funname) (fs ft : fstate) :=
  [/\ fscs fs = fscs ft, fmem fs = fmem ft &
      forall fd, get_fundef (p_funcs p) fn = Some fd ->
        mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) (fvals fs) =
        mapM2 ErrType truncate_val (map eval_atype (f_tyin fd)) (fvals ft)].
Definition spec_st : EquivSpec :=
  {| rpreF_ := fun fn1 fn2 fs ft => fn1 = fn2 /\ pre_st fn1 fs ft
   ; rpostF_ := fun _ _ _ _ fr1 fr2 => fr1 = fr2 |}.
Lemma eq_globs_st : p_globs p' = p_globs p.
Proof using Hp. by case: (c2a_prog_inv Hp). Qed.
Lemma call_st R Q ii xs1 f es1 c0 xs2 es2 c1 :
  (forall s t vs, R s t -> sem_pexprs (wdb := true) (p_globs p) s es1 = ok vs ->
     sem_pre (wa := withassert) p f (mk_fstate vs s) = ok tt ->
     exists2 t0, esem (wa := withassert_nocontract) p' ev c0 t = ok t0 &
     exists2 vs', sem_pexprs (wdb := true) (p_globs p') t0 es2 = ok vs' &
     rpreF (eS := spec_st) f f (mk_fstate vs s) (mk_fstate vs' t0) /\
     forall fr s', sem_post (wa := withassert) p f vs fr = ok tt ->
       upd_estate (wdb := true) (p_globs p) xs1 fr s = ok s' ->
       exists2 t', (Let t1 := upd_estate (wdb := true) (p_globs p') xs2 fr t0 in
                    esem (wa := withassert_nocontract) p' ev c1 t1) = ok t' & Q s' t') ->
  wequiv_rec (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev spec_st R
    [:: MkI ii (Ccall xs1 f es1)] (c0 ++ MkI ii (Ccall xs2 f es2) :: c1) Q.
Proof.
move=> h s t hR.
rewrite isem_cmd_cat /=.
rewrite Eqit.bind_ret_r /isem_pexprs.
case hes: (sem_pexprs (wdb := true) (p_globs p) s es1) => [vs | e]; last first.
- rewrite /= bind_throw; apply xrutt.xrutt_CutL => //.
  by rewrite /core_logics.errcutoff /is_error /Subevent.subevent /CategoryOps.resum /fromErr mid12.
rewrite /= Eqit.bind_ret_l /isem_pre.
case hpre: (sem_pre (wa := withassert) p f (mk_fstate vs s)) => [[] | e]; last first.
- rewrite /= bind_throw; apply xrutt.xrutt_CutL => //.
  by rewrite /core_logics.errcutoff /is_error /Subevent.subevent /CategoryOps.resum /fromErr mid12.
have [t0 hc0 [vs' hes2 [hPf hpost]]] := h _ _ _ hR hes hpre.
rewrite /= Eqit.bind_ret_l (esem_i_bodyP hc0) /= Eqit.bind_ret_l hes2 /= Eqit.bind_ret_l /sem_pre /= Eqit.bind_ret_l.
rewrite Eqit.bind_bind.
apply xrutt_facts.xrutt_bind with (rpostF (eS := spec_st) f f (mk_fstate vs s) (mk_fstate vs' t0)).
+ by apply (@wequiv_fun_rec _ _ _ _ _ _ _ _ _ _ p p' ev ev spec_st ii ii f f).
move=> fr fr2 /= ?; subst fr2; rewrite /isem_post.
case hpo: (sem_post (wa := withassert) p f vs fr) => [[] | e]; last first.
- rewrite /= bind_throw; apply xrutt.xrutt_CutL => //.
  by rewrite /core_logics.errcutoff /is_error /Subevent.subevent /CategoryOps.resum /fromErr mid12.
case hup: (upd_estate (wdb := true) (p_globs p) xs1 fr s) => [s' | e]; last first.
- rewrite /= Eqit.bind_ret_l /= /iresult; apply xrutt.xrutt_CutL => //.
  by rewrite /core_logics.errcutoff /is_error /Subevent.subevent /CategoryOps.resum /fromErr mid12.
have [t' ht' hQ] := hpost _ _ hpo hup.
move: ht'; case hup': upd_estate => [t1 | //] /= hc1.
rewrite !Eqit.bind_ret_l (esem_i_bodyP hc1).
by apply xrutt.xrutt_Ret.
Qed.
Lemma esem_asserts_ok (P : prog) ii l (s : estate) :
  (forall a, List.In a l -> sem_eassert (p_globs P) s a.2 = ok true) ->
  esem (wa := withassert_nocontract) P ev (assert_all ii l) s = ok s.
Proof.
elim: l => [ | a l ih] //= h.
rewrite /esem /= /sem_assert /= (h a (or_introl erefl)) /=.
by apply ih => a' ha'; apply h; right.
Qed.
Lemma c2a_call_st X Y ii lvs f es fd ci acc acc' c' :
  get_fundef (p_funcs p) f = Some fd -> f_contract fd = Some ci ->
  Sv.Subset (vars_I (MkI ii (Ccall lvs f es))) Y -> Sv.Subset Y X ->
  call_with_contract fresh_var_ident ii X acc lvs f es (f_tyin fd) ci = ok (acc', c') ->
  wequiv_rec (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev spec_st
    (st_eq_on Y) [:: MkI ii (Ccall lvs f es)] c' (st_eq_on Y).
Proof using Hp.
move=> hfd hci hsub hYX /call_with_contractP [acc1 [ys [c [ds [-> hargs htyds hds huds]]]]].
have [_ _ _ hchk] := c2a_prog_inv Hp.
have [[htyi htyo htyp] hup huip huir hsres hpreC hpostC hdisj] := check_contractP (hchk _ _ hfd) hci.
rewrite vars_I_call /vars_lvals in hsub.
have hesX : Sv.Subset (read_es es) X by SvD.fsetdec.
have hlvX : Sv.Subset (vrvs lvs) X by SvD.fsetdec.
have [hacc hwc /(_ hesX) hargsF] := call_argsP hargs.
have [htyys hbasic] := call_args_vtype hargs htyi.
have htyys' : [seq vtype (v_var y) | y <- ys] = [seq vtype (v_var x) | x <- f_iparams ci].
+ by rewrite htyys htyi.
rewrite catA; apply call_st => s t vs hst hes hpre.
have [vargs [Sp [hvargs hSp hpreSp]]] := (sem_preE _ hfd hci).1 hpre.
case: (hst) => hst1 hst2 hst3.
have hes' : sem_pexprs (wdb := true) (p_globs p') t es = ok vs.
+ rewrite eq_globs_st -hes; apply: eq_on_sem_pexprs => //.
  by apply/eq_on_mode => z hz; symmetry; apply hst3; clear -hz hsub; SvD.fsetdec.
have [t1 hc [hs1 hm1 hf1 hv1]] := call_args_st (P := p') (wa := withassert_nocontract) ev hargs htyi hesX hes' hvargs.
have htyv : map type_of_val vargs = [seq eval_atype (vtype (v_var y)) | y <- ys].
+ by rewrite (truncate_types hvargs) -htyys -map_comp.
have hR0 : ren_on (Mvar.empty var) Sv.empty (evm t1) (evm (Estate (escs s) (emem s) Vm.init)).
+ by move=> z; SvD.fsetdec.
have hF := forall2_zip_get (Q := vars_l (f_iparams ci)) (vt0 := evm t1) (vt := evm t1) htyys' hargsF
  (fun _ _ _ _ => erefl) (forall2_trunc (sem_pexprs_lvars hv1) htyv).
have hren := ren_on_write (spp := spp) (sip := sip) hR0 htyys' hSp hF.
have hasserts : esem (wa := withassert_nocontract) p' ev
   (assert_all ii [seq rename_assertion (rename_map (f_iparams ci) ys) i | i <- f_pre ci]) t1 = ok t1.
+ apply esem_asserts_ok => a /List.in_map_iff [a0 [<- ha0]] /=.
  rewrite eq_globs_st /rename_map (rename_eassertP _ _ hren); first exact: hpreSp.
  + by rewrite hm1 -hst2; have [_ ->] := write_vars_scs_mem hSp.
  by have := hpreC _ ha0; SvD.fsetdec.
exists t1; first by rewrite esem_cat hc /= hasserts.
exists vargs => //.
split.
+ split => //; split => //=; first by rewrite hs1 hst1.
  + by rewrite hm1 hst2.
  by move=> fd0; rewrite hfd => -[<-]; rewrite hvargs (mapM2_truncate_idem hvargs).
move=> fr s' hpo hupd.
have [vargs2 [Sp2 [Sq [hvargs2 hSp2 hSq hpostSq]]]] := (sem_postE _ _ hfd hci).1 hpo.
move: hvargs2; rewrite hvargs => -[?]; subst vargs2.
move: hupd; rewrite /upd_estate => hupd.
have hY1 : evm s =[Y] evm t1.
+ by move=> z hz; rewrite hst3 // hf1 //; left; SvD.fsetdec.
have hstw : st_eq_on Y (with_scs (with_mem s (fmem fr)) (fscs fr)) (with_scs (with_mem t1 (fmem fr)) (fscs fr)) by split.
have [t2 hw2 hst2'] := dests_write_st hYX hds hstw hupd.
rewrite eq_globs_st hw2 /=.
exists t2 => //.
have hwd : write_vars (wdb := true) ds (fvals fr) (with_scs (with_mem t1 (fmem fr)) (fscs fr)) = ok t2.
+ by rewrite (write_vars_lvals _ (p_globs p)).
set rpost := read_easserts [seq a.2 | a <- f_post ci].
have hfr : forall x y : var_i,
    Sv.In y X /\ (Sv.In x rpost -> ~ Sv.In y (vrvs lvs)) \/ ~ Sv.In y X /\ Sv.In y acc1 ->
    Sv.In x rpost -> Vm.get (sm := partial) (evm t2) y = Vm.get (sm := partial) (evm t1) y.
+ move=> x y hxy hx; symmetry; apply: (write_vars_eq_ex hwd) => /sv_of_listP /vars_lP.
  by apply: (dests_not_in hds hlvX); case: hxy => [[? /(_ hx) ?] | ?]; [left | right].
have hF1 := forall2_zip_get (Q := rpost) htyys' hargsF hfr (forall2_trunc (sem_pexprs_lvars hv1) htyv).
have hR1 : ren_on (Mvar.empty var) Sv.empty (evm t2) (evm (Estate (fscs fr) (fmem fr) Vm.init)).
+ by move=> z; SvD.fsetdec.
have hren1 := ren_on_write (spp := spp) (sip := sip) hR1 htyys' hSp2 hF1.
have hT : List.Forall2 (fun _ _ : var_i => True) (f_ires ci) ds.
+ by elim: (f_ires ci) (ds) htyds => [ | x xs ih] [ | d ds'] //= [_ /ih h]; constructor.
have hF2 := forall2_zip_get (Q := vars_l (f_ires ci)) (vt0 := evm t2) (vt := evm t2) htyds hT
  (fun _ _ _ _ => erefl) (write_vars_get_uniq (spp := spp) huds hwd).
have hren2 := ren_on_write (spp := spp) (sip := sip) hren1 htyds hSq hF2.
apply esem_asserts_ok => a /List.in_map_iff [a1 [<- /List.in_map_iff [a0 [<- ha0]]]] /=.
have hrp : Sv.Subset (read_eassert a0.2) rpost.
+ rewrite /rpost; elim: (f_post ci) ha0 => //= a2 l ih [<- | /ih]; rewrite read_easserts_cons; SvD.fsetdec.
rewrite eq_globs_st rename_map_cat; last by rewrite -(size_map (fun x : var_i => vtype x)) -htyys' size_map.
rewrite /rename_map (rename_eassertP _ _ hren2); first exact: hpostSq ha0.
+ have [_ ->] := write_vars_scs_mem hwd; have [_ ->] := write_vars_scs_mem hSq.
  by have [_ ->] := write_vars_scs_mem hSp2.
by have := hpostC _ ha0; rewrite /contract_vars; clear -hrp; SvD.fsetdec.
Qed.
#[local] Lemma checker_st_eq_onP_st : Checker_eq p p' checker_st_eq_on.
Proof using Hp. by apply checker_st_eq_onP; rewrite eq_globs_st. Qed.
#[local] Lemma checker_a_st_eq_onP_st : Checker_a_eq p p' checker_a_st_eq_on.
Proof using Hp. by apply checker_a_st_eq_onP; rewrite eq_globs_st. Qed.
Lemma c2a_call_nc_st Y ii lvs f es :
  Sv.Subset (vars_I (MkI ii (Ccall lvs f es))) Y ->
  wequiv_rec (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev spec_st
    (st_eq_on Y) [:: MkI ii (Ccall lvs f es)] [:: MkI ii (Ccall lvs f es)] (st_eq_on Y).
Proof using Hp.
rewrite vars_I_call /vars_lvals => hsub.
apply wequiv_call_wa with (Pf := rpreF (eS := spec_st)) (Qf := rpostF (eS := spec_st)) (Rv := eq).
+ rewrite -eq_globs_st; apply read_es_st_eq_on; clear -hsub; SvD.fsetdec.
+ by [].
+ by move=> t s vs _ [h1 h2 _] <-; split => //; split.
+ by [].
+ exact: (@wequiv_fun_rec _ _ _ _ _ _ _ _ _ _ p p' ev ev spec_st ii ii f f).
move=> fs1 fs2 fr1 fr2 _ /= <-; rewrite /upd_estate -eq_globs_st => s t s' [h1 h2 h3] hw.
have hrd : Sv.Subset (read_rvs lvs) Y by clear -hsub; SvD.fsetdec.
have [|t' ht' hst] := write_lvals_st_eq_on hrd (i1 := with_scs (with_mem s (fmem fr1)) (fscs fr1)) (i2 := with_scs (with_mem t (fmem fr1)) (fscs fr1)) _ hw.
+ by split.
exists t' => //; apply: st_rel_weaken hst => ??; apply eq_onI; clear; SvD.fsetdec.
Qed.
#[local] Hint Resolve checker_st_eq_onP_st checker_a_st_eq_onP_st : core.
Let Pi_st (i : instr) :=
  forall X Y acc acc' c', Sv.Subset (vars_I i) Y -> Sv.Subset Y X ->
  c2a_i fresh_var_ident p X acc i = ok (acc', c') ->
  wequiv_rec (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev spec_st
    (st_eq_on Y) [:: i] c' (st_eq_on Y).

Let Pr_st (ir : instr_r) := forall ii, Pi_st (MkI ii ir).

Let Pc_st (c : cmd) :=
  forall X Y acc acc' c', Sv.Subset (vars_c c) Y -> Sv.Subset Y X ->
  c2a_c (c2a_i fresh_var_ident p X) acc c = ok (acc', c') ->
  wequiv_rec (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev spec_st
    (st_eq_on Y) c c' (st_eq_on Y).

Lemma c2a_body_st : forall c, Pc_st c.
Proof using Hp.
apply (cmd_rect (Pr := Pr_st) (Pi := Pi_st) (Pc := Pc_st)).
+ done.
+ by move=> X Y acc acc' c' _ _ [_ <-]; apply wequiv_nil.
+ move=> i c Hi Hc X Y acc acc' c' hsub hYX /=.
  t_xrbindP => -[acc1 ci] hci -[acc2 cc] hcc _ <-.
  rewrite vars_c_cons in hsub.
  rewrite -cat1s; apply wequiv_cat with (st_eq_on Y).
  + by apply: (Hi _ _ _ _ _ _ hYX hci); clear -hsub; SvD.fsetdec.
  by apply: (Hc _ _ _ _ _ _ hYX hcc); clear -hsub; SvD.fsetdec.
{ move=> x tg ty e ii X Y acc acc' c' hsub _ [_ <-].
  rewrite vars_I_assgn /vars_lval in hsub.
  apply wequiv_assgn_rel_eq with checker_st_eq_on Y => //.
  all: by split; try done; rewrite /read_es /read_rvs /=; clear -hsub; SvD.fsetdec. }
{ move=> xs tg o es ii X Y acc acc' c' hsub _ [_ <-].
  rewrite vars_I_opn /vars_lvals in hsub.
  apply wequiv_opn_rel_eq with checker_st_eq_on Y => //.
  all: by split; try done; clear -hsub; SvD.fsetdec. }
{ move=> xs o es ii X Y acc acc' c' hsub _ [_ <-].
  rewrite vars_I_syscall /vars_lvals in hsub.
  apply wequiv_syscall_rel_eq_core with (ce := checker_st_eq_on) (d := Y) (de := Y).
  + exact: checker_st_eq_onP_st.
  1,2: by split; try done; clear -hsub; SvD.fsetdec.
  exact: wrequiv_eq. }
{ move=> a ii X Y acc acc' c' hsub _ [_ <-].
  rewrite vars_I_assert in hsub.
  apply wequiv_assert_rel_eq with (ca := checker_a_st_eq_on) (d := Y) (de := Y) => //.
  by split; try done; clear -hsub; SvD.fsetdec. }
{ move=> e c1 c2 Hc1 Hc2 ii X Y acc acc' c' hsub hYX /=.
  t_xrbindP => -[acc1 c1'] hc1 -[acc2 c2'] hc2 _ <-.
  rewrite vars_I_if in hsub.
  apply wequiv_if_rel_eq with checker_st_eq_on Y Y Y => //.
  + by split; try done; clear -hsub; SvD.fsetdec.
  + by apply: (Hc1 _ _ _ _ _ _ hYX hc1); clear -hsub; SvD.fsetdec.
  by apply: (Hc2 _ _ _ _ _ _ hYX hc2); clear -hsub; SvD.fsetdec. }
{ move=> v dir lo hi c Hc ii X Y acc acc' c' hsub hYX /=.
  t_xrbindP => -[acc1 c1'] hc _ <-.
  rewrite vars_I_for in hsub.
  apply wequiv_for_rel_eq with checker_st_eq_on Y Y => //.
  + by split => //; rewrite /read_es /= read_eE; clear -hsub; SvD.fsetdec.
  + by split; try done; clear -hsub; SvD.fsetdec.
  by apply: (Hc _ _ _ _ _ _ hYX hc); clear -hsub; SvD.fsetdec. }
{ move=> a c e info c2 Hc Hc2 ii X Y acc acc' c'' hsub hYX /=.
  t_xrbindP => -[acc1 c1'] hc -[acc2 c2'] hc2 _ <-.
  rewrite vars_I_while in hsub.
  apply wequiv_while_rel_eq with checker_st_eq_on Y => //.
  + by split; try done; clear -hsub; SvD.fsetdec.
  + by apply: (Hc _ _ _ _ _ _ hYX hc); clear -hsub; SvD.fsetdec.
  by apply: (Hc2 _ _ _ _ _ _ hYX hc2); clear -hsub; SvD.fsetdec. }
move=> xs f es ii X Y acc acc' c' hsub hYX /=.
case hfd: get_fundef => [fd | //]; case hci: f_contract => [ci | ].
+ exact: c2a_call_st hfd hci hsub hYX.
by move=> [_ <-]; apply: c2a_call_nc_st hsub.
Qed.


Lemma c2a_fun_st fn :
  wiequiv_f (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev
    (rpreF (eS := spec_st)) fn fn (rpostF (eS := spec_st)).
Proof using Hp.
apply fun_ind_st => {}fn _ fs ft [<- hpre] fd hfd.
move: (c2a_get_fundef Hp fn); rewrite hfd => -[fd' hc2a hfd'].
exists fd' => // hpre_s s hinit.
have [acc [body' [hbody [_ hcontr htyin hparams htyout hres hextra] [ii hb]]]] := c2a_fdP hc2a.
have [_ _ _ hchk] := c2a_prog_inv Hp.
have hinit' : initialize_funcall p' ev fd' ft = ok s.
+ move: hinit; case: hpre => hscs hmem /(_ _ hfd) htr.
  rewrite /initialize_funcall htyin hparams hextra /estate0 hscs hmem /dc_truncate_val /= htr.
  by [].
exists s => //.
move: hb hbody hcontr; rewrite /c2a_X; case hci: (f_contract fd) => [ci | ] /= hb hbody hcontr; last first.
+ exists (fun s1 s2 => s1 = s /\ s2 = s), (st_eq_on (vars_fd (pT := progUnit) fd)), body', [::].
  split => //; first by rewrite hb cats0.
  + have hb' := c2a_body_st (c := f_body fd) (X := Sv.union (vars_fd (pT := progUnit) fd) Sv.empty) (Y := vars_fd (pT := progUnit) fd) ltac:(rewrite /vars_fd; clear; SvD.fsetdec) ltac:(clear; SvD.fsetdec) hbody.
    eapply wkequiv_weaken; last exact hb'.
    1,2,4: by [].
    by move=> ?? [-> ->].
  move=> s1 s2 fr1 hst hf _; exists s2 => //; exists fr1 => //.
  have hfin := finalize_eq_on (esym htyout) (esym hres); apply: hfin hf.
  by apply: st_rel_weaken hst => ??; apply eq_onI; rewrite /vars_fd; clear; SvD.fsetdec.
have [[htyi htyo htyp] hup huip huir hsres hpreC hpostC hdisj] := check_contractP (hchk _ _ hfd) hci.
have hdz : forall z, Sv.In z (contract_vars ci) -> ~ Sv.In z (vars_fd (pT := progUnit) fd) by apply/disjointP.
have [vargs [Sp [hvargs hSp hpreSp]]] := (sem_preE _ hfd hci).1 hpre_s.
move: hinit; rewrite /initialize_funcall /dc_truncate_val /= hvargs /= => hinit.
set rpost := read_easserts [seq a.2 | a <- f_post ci].
set R1 := Sv.inter (vars_l (f_iparams ci)) rpost.
have htyv : map type_of_val vargs = [seq eval_atype (vtype (v_var x)) | x <- f_iparams ci].
+ by rewrite (truncate_types hvargs) -htyi -map_comp.
exists (fun s1 s2 => s1 = s /\ s2 = s),
  (fun s1 s2 => st_eq_on (vars_fd (pT := progUnit) fd) s1 s2 /\ evm s2 =[R1] evm Sp),
  (copy_es ii rpost (f_iparams ci) (f_tyin fd) [seq Plvar i | i <- f_params fd]
     ++ assert_all ii (map assume_assertion
          (map (rename_assertion (rename_map (f_iparams ci) (f_params fd))) (f_pre ci))) ++ body'),
  (copy_es ii (Sv.inter rpost (vars_l (res_cast (f_ires ci) (f_res fd) (f_tyout fd))))
     (f_ires ci) (f_tyout fd) [seq Plvar i | i <- f_res fd]
   ++ assert_all ii (map ensures_assertion
     (map (rename_assertion (rename_map (f_ires ci) (res_ren (f_ires ci) (f_res fd) (f_tyout fd))))
        (f_post ci)))).
split => //; first by rewrite hb -!catA.
+ rewrite catA -[f_body fd]cat0s.
  apply wequiv_cat with (fun s1 s2 => st_eq_on (vars_fd (pT := progUnit) fd) s1 s2 /\ evm s2 =[R1] evm Sp).
  + apply wequiv_basic_esem => // s1 s2 s1' [-> ->] [<-].
    have hdis : forall x, Sv.In x (vars_l (f_iparams ci)) -> ~ Sv.In x (read_es [seq Plvar i | i <- f_params fd]).
    + move=> x hx; rewrite vars_l_read_es => hx'.
      apply: (hdz x); rewrite /contract_vars /vars_fd; clear -hx hx'; SvD.fsetdec.
    have htyp' : map type_of_val vargs = [seq eval_atype (vtype (v_var x)) | x <- f_params fd].
    + by rewrite (truncate_types hvargs) -htyp -map_comp.
    have hrd : sem_pexprs (wdb := true) (p_globs p') s [seq Plvar i | i <- f_params fd] = ok vargs.
    + apply: write_vars_read hup _ (mapM2_truncate_defined hvargs) hinit.
      by rewrite (mapM2_truncate_val_has_type hvargs) -htyp -map_comp.
    have [t1 hcp [hs1 hm1 hf1 hsel]] := copy_es_sel (P := p') (wa := withassert_nocontract) ev ii rpost huip hdis htyi hrd (mapM2_truncate_idem hvargs).
    have hparams_s := write_vars_get (spp := spp) hup htyp' hinit.
    have hpar' : List.Forall2 (fun (y : var_i) v =>
        Vm.get (sm := partial) (evm s) y = vm_truncate_val (eval_atype (vtype y)) v) (f_params fd) vargs.
    + by move: hparams_s htyp'; elim => //= y v ys vs hy _ ih [hv /ih h]; constructor => //; rewrite hy vm_truncate_val_eq.
    have htypi : [seq vtype (v_var y) | y <- f_params fd] = [seq vtype (v_var x) | x <- f_iparams ci].
    + by rewrite htyp htyi.
    have hP : List.Forall2 (fun _ y : var_i => Sv.In y (vars_l (f_params fd))) (f_iparams ci) (f_params fd).
    + elim: (f_iparams ci) (f_params fd) htypi => [ | x xs ih] [ | y ys] //= [_ /ih h].
      constructor; first by SvD.fsetdec.
      by apply: List.Forall2_impl h => ? ? ?; SvD.fsetdec.
    have hF := forall2_zip_get (Q := vars_l (f_iparams ci)) (vt0 := evm s) (vt := evm t1) htypi hP
      (fun x y hy _ => hf1 y (fun h => hdz y ltac:(rewrite /contract_vars; SvD.fsetdec) ltac:(rewrite /vars_fd; SvD.fsetdec))) hpar'.
    have hR0 : ren_on (Mvar.empty var) Sv.empty (evm t1) (evm (Estate (fscs fs) (fmem fs) Vm.init)).
    + by move=> z; SvD.fsetdec.
    have hren := ren_on_write (spp := spp) (sip := sip) hR0 htypi hSp hF.
    exists t1.
    + rewrite esem_cat hcp /=; apply esem_asserts_ok => _ /List.in_map_iff [a1 [<- /List.in_map_iff [a [<- ha]]]] /=.
      rewrite eq_globs_st /rename_map (rename_eassertP _ _ hren); first exact: hpreSp ha.
      + rewrite hm1; have [_ ->] := write_vars_scs_mem hinit; have [_ ->] := write_vars_scs_mem hSp.
        by [].
      by have := hpreC _ ha; SvD.fsetdec.
    split.
    + split; [by rewrite hs1 | by rewrite hm1 | move=> z hz].
      rewrite hf1 // => hz'; apply: (hdz z) hz; rewrite /contract_vars; SvD.fsetdec.
    move=> z hz; rewrite /R1 in hz.
    apply: (forall2_eq_on hsel (write_vars_get (spp := spp) huip htyv hSp)); SvD.fsetdec.
  have hb' := c2a_body_st (c := f_body fd) (X := Sv.union (vars_fd (pT := progUnit) fd) (contract_vars ci)) (Y := vars_fd (pT := progUnit) fd) ltac:(rewrite /vars_fd; clear; SvD.fsetdec) ltac:(clear; SvD.fsetdec) hbody.
  have hwr := c2a_write hbody.
  apply: wkequiv_eq_pred => s0 t0 [h0 hIP].
  have := wequiv_write2 hb' (s2_ := t0).
  move=> h; eapply wkequiv_weaken; last exact h.
  1,2: by [].
  + by move=> ?? [-> ->].
  move=> _ _ o1 o2 _ [hex hst]; split => // z hz.
  rewrite -hIP // hex //.
  move=> /hwr [hw | hX].
  + by apply: (hdz z); rewrite /contract_vars /vars_fd /vars_c; move: hz; rewrite /R1; clear -hw; SvD.fsetdec.
  by apply: hX; move: hz; rewrite /contract_vars /R1; clear; SvD.fsetdec.
move=> s1 s2 fr1 [[hst1 hst2 hst3] hIP] hf hpo.
have := hf; rewrite {1}/finalize_funcall; t_xrbindP => vsr hvsr vres hvres hfr.
have hvsr2 : sem_pexprs (wdb := true) (p_globs p') s2 [seq Plvar i | i <- f_res fd] = ok vsr.
+ rewrite sem_pexprs_get_var -hvsr.
  have : forall z, Sv.In z (vars_l (f_res fd)) -> Vm.get (sm := partial) (evm s1) z = Vm.get (sm := partial) (evm s2) z.
  + by move=> z hz; apply hst3; rewrite /vars_fd; clear -hz; SvD.fsetdec.
  elim: (f_res fd) => //= x xs ih hx.
  rewrite ih; last by move=> z hz; apply hx; rewrite /=; clear -hz; SvD.fsetdec.
  have hxe : Vm.get (sm := partial) (evm s2) x = Vm.get (sm := partial) (evm s1) x.
  + by apply Vm.get_eq_mode => //; symmetry; apply hx; rewrite /=; clear; SvD.fsetdec.
  by rewrite /get_var hxe.
move: hvres; rewrite /dc_truncate_val /= => hvres.
have [vargs2 [Sp2 [Sq [hvargs2 hSp2 hSq hpostSq]]]] := (sem_postE _ _ hfd hci).1 hpo.
move: hvargs2; rewrite hvargs => -[?]; subst vargs2.
rewrite -hfr /= in hSq hSp2.
have hdisr : forall x, Sv.In x (vars_l (f_ires ci)) -> ~ Sv.In x (read_es [seq Plvar i | i <- f_res fd]).
+ move=> x hx; rewrite vars_l_read_es => hx'.
  apply: (hdz x); rewrite /contract_vars /vars_fd; clear -hx hx'; SvD.fsetdec.
set C := Sv.inter rpost (vars_l (res_cast (f_ires ci) (f_res fd) (f_tyout fd))).
have [t3 hc [hs3 hm3 hf3 hsel]] := copy_es_sel (P := p') (wa := withassert_nocontract) ev ii C huir hdisr htyo hvsr2 hvres.
have hvsr3 : sem_pexprs (wdb := true) (p_globs p') t3 [seq Plvar i | i <- f_res fd] = ok vsr.
+ rewrite -hvsr2; apply: eq_on_sem_pexprs => // z; rewrite vars_l_read_es => hz.
  apply: Vm.get_eq_mode => //; apply: hf3 => hz'; apply: (hdz z); rewrite /contract_vars /vars_fd; SvD.fsetdec.
have hR1 : ren_on (Mvar.empty var) (Sv.diff R1 (vars_l (f_ires ci))) (evm t3) (evm Sp2).
+ apply: ren_on_empty => z hz; rewrite hf3; last by SvD.fsetdec.
  rewrite hIP; last by SvD.fsetdec.
  have := write_vars_eq_on2 (Z := Sv.empty) hSp hSp2 (fun z (h : Sv.In z Sv.empty) => ltac:(SvD.fsetdec)).
  by move=> h; apply h; move: hz; rewrite /R1; SvD.fsetdec.
have hsubC : Sv.Subset (Sv.inter rpost (vars_l (res_cast (f_ires ci) (f_res fd) (f_tyout fd)))) C.
+ by rewrite /C; SvD.fsetdec.
have hF := exit_vals (spp := spp) (sip := sip) (wa := withassert) (sm := partial) (ep := ep) htyo (sem_pexprs_lvars hvsr3) hvres hsel hsubC.
have hren := ren_on_write (spp := spp) (sip := sip) hR1 (res_ren_vtype hsres htyo) hSq hF.
exists t3.
+ rewrite esem_cat hc /=; apply esem_asserts_ok => _ /List.in_map_iff [a1 [<- /List.in_map_iff [a [<- ha]]]] /=.
  have hrp : Sv.Subset (read_eassert a.2) rpost.
  + rewrite /rpost; elim: (f_post ci) ha => //= a0 l ih [<- | /ih]; rewrite read_easserts_cons; SvD.fsetdec.
  rewrite eq_globs_st /rename_map (rename_eassertP _ _ hren); first exact: hpostSq ha.
  + have [_ ->] := write_vars_scs_mem hSq; have [_ ->] := write_vars_scs_mem hSp2.
    by rewrite hm3 -hst2.
  by have := hpostC _ ha; rewrite /R1 /contract_vars; clear -hrp; SvD.fsetdec.
exists fr1 => //.
have hfin := finalize_eq_on (esym htyout) (esym hres); apply: hfin hf.
split; [by rewrite hs3 | by rewrite hm3 | move=> z hz].
rewrite hf3; first by apply: hst3; rewrite /vars_fd; SvD.fsetdec.
move=> hz'; apply: (hdz z); rewrite /contract_vars /vars_fd; SvD.fsetdec.
Qed.

Lemma c2a_src_tgt fn :
  wiequiv_f (wa1 := withassert) (wa2 := withassert_nocontract) p p' ev ev
    (rpreF (eS := eq_spec)) fn fn (rpostF (eS := eq_spec)).
Proof using Hp.
move=> fs _ [_ <-].
have h : rpreF (eS := spec_st) fn fn fs fs by split => //; split.
have := c2a_fun_st h.
by apply xrutt_facts.xrutt_weaken.
Qed.

End SRC_TGT.


(* In the partial mode: when the transformed program runs without failure,
   its assertions evaluated and its assumptions raising the event
   [inj (Assume l)], on arguments on which the precondition of the source
   holds, the source runs with the same results, its contracts evaluated. *)
Theorem contracts_to_asserts_tgt_src :
  forall {asm_op syscall_state : Type} {ep : EstateParams syscall_state}
    {spp : SemPexprParams} {sip : SemInstrParams asm_op syscall_state}
    {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}
    (inj : forall T, AssumeEvent T -> E T)
    (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident)
    (p p' : prog) (ev : extra_val_t),
  contracts_to_asserts_prog fresh_var_ident p = ok p' ->
  forall fn,
  wiequiv_f (wa1 := withassert_nocontract) (wa2 := withassert) (keep1 := Some inj) (keep2 := None)
    p' p ev ev
    (fun fn1 fn2 ft fs =>
       rpreF (eS := eq_spec) fn1 fn2 ft fs /\ sem_pre (wa := withassert) p fn2 fs = ok tt)
    fn fn (rpostF (eS := eq_spec)).
Proof. by move=> > hp fn; exact: (c2a_tgt_src _ _ hp (fn := fn)). Qed.

(* In the partial mode: when the source runs without failure, its contracts
   evaluated, the transformed program runs with the same results, its
   assertions evaluated. *)
Theorem contracts_to_asserts_src_tgt :
  forall {asm_op syscall_state : Type} {ep : EstateParams syscall_state}
    {spp : SemPexprParams} {sip : SemInstrParams asm_op syscall_state}
    {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}
    (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident)
    (p p' : prog) (ev : extra_val_t),
  contracts_to_asserts_prog fresh_var_ident p = ok p' ->
  forall fn,
  wiequiv_f (wa1 := withassert) (wa2 := withassert_nocontract)
    p p' ev ev (rpreF (eS := eq_spec)) fn fn (rpostF (eS := eq_spec)).
Proof. by move=> > hp fn; exact: (c2a_src_tgt _ hp (fn := fn)). Qed.
