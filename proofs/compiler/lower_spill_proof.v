(* ** Imports and settings *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.

From ITree Require ITree.

Require Import psem compiler_util.
Require Import pseudo_operator sopn lower_spill.
Import Utf8 Uint63.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Local Open Scope seq_scope.

Section WITH_PARAMS.

Context
  {wsw : WithSubWord}
  {dc  : DirectCall}
  {asm_op syscall_state : Type}
  {ep  : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {LC  : LoopCounter}
  {pT  : progT}
  {sCP : semCallParams}
  (fresh_var_ident : v_kind -> instr_info -> int -> string -> atype -> Ident.ident)
  (spill_to_mmx : var -> bool)
  (p p' : prog) (ev : extra_val_t)
  (spill_prog_ok : spill_prog fresh_var_ident spill_to_mmx p = ok p').

Notation gd := (p_globs p).

Lemma is_spill_opP o :
  is_reflect (fun p => Opseudo_op (Ospill p.1 p.2)) o (is_spill_op o).
Proof.
case: o => [[]||]; try by constructor.
move=> ?? /=; rewrite -[_ (Ospill _ _)]/((fun p => _ (Ospill p.1 p.2)) (_, _)).
exact: Is_reflect_some.
Qed.

Lemma eq_globs : gd = p_globs p'.
Proof using spill_prog_ok. by move: spill_prog_ok; rewrite /spill_prog; t_xrbindP => ? _ <-. Qed.

Lemma eq_p_extra : p_extra p = p_extra p'.
Proof using spill_prog_ok. by move: spill_prog_ok; rewrite /spill_prog; t_xrbindP => ? _ <-. Qed.

Record spill_info := {
  get_spill : instr_info -> var -> cexec var;
  X : Sv.t;
  get_spillP :
    forall ii x sx, get_spill ii x = ok sx -> vtype x = vtype sx /\ ~Sv.In sx X;
  get_spill_ii :
    forall ii x sx, get_spill ii x = ok sx -> forall ii', get_spill ii' x = ok sx;
  get_spill_inj :
    forall ii ii' x x' sx, get_spill ii x = ok sx -> get_spill ii' x' = ok sx -> x = x'
}.

Definition valid_env (S:spill_info) (env : spill_env) (vm1 vm2 : Vm.t) :=
  vm1 =[S.(X)] vm2 /\
  forall x, Sv.In x env ->
  Sv.In x S.(X) /\
  exists2 sx, (forall ii, get_spill S ii x = ok sx) & vm2.[x] = vm2.[sx].

Lemma update_lvP S (wdb: enforce_defined_variables) gd env lv s1 s1' vm2 v :
  valid_env S env (evm s1) vm2 ->
  write_lval gd lv v s1  = ok s1' ->
  Sv.Subset (vars_lval lv) S.(X) ->
  exists2 vm2',
    write_lval gd lv v (with_vm s1 vm2) = ok (with_vm s1' vm2') &
    valid_env S (update_lv env lv) (evm s1') vm2'.
Proof.
  move=> [heqon hspill] hw hsub.
  case: (write_lval_eq_on (X:=S.(X)) (vm1 := vm2) _ hw _) => //.
  + by move: hsub; rewrite /vars_lval; clear; SvD.fsetdec.
  move=> vm2' hw' heqon'; exists vm2' => //; split.
  + by apply: eq_onI heqon'; clear; SvD.fsetdec.
  move=> x hin; have hin' : Sv.In x (Sv.diff env (vrv lv)).
  + by case: (lv) hin hsub; rewrite /vars_lval => /=; clear; SvD.fsetdec.
  case: (hspill x); first by clear -hin'; SvD.fsetdec.
  move=> hIn [sx hget hvm]; split => //; exists sx => //.
  have := vrvP hw'; rewrite !evm_with_vm => {hw' hw} heq.
  rewrite -(heq x); last by clear -hin'; SvD.fsetdec.
  rewrite -(heq sx) //.
  have [_ ] := (get_spillP (hget dummy_instr_info)).
  by move: hsub; rewrite /vars_lval; clear; SvD.fsetdec.
Qed.

Lemma update_lvsP S (wdb: enforce_defined_variables) gd env lvs s1 s1' vm2 vs :
  valid_env S env (evm s1) vm2 ->
  write_lvals gd s1 lvs vs = ok s1' ->
  Sv.Subset (vars_lvals lvs) S.(X) ->
  exists2 vm2',
    write_lvals gd (with_vm s1 vm2) lvs vs = ok (with_vm s1' vm2') &
    valid_env S (update_lvs env lvs) (evm s1') vm2'.
Proof.
  elim: lvs vs env s1 vm2.
  + by move=> [] //= env s1 vm2 hval [<-] _; eauto.
  move=> lv lvs hrec [] //= v vs env s1 vm2 hval.
  t_xrbindP => s1'' hw hws.
  rewrite /vars_lvals read_rvs_cons vrvs_cons => hsub.
  case: (update_lvP hval hw); first by rewrite /vars_lval; clear -hsub; SvD.fsetdec.
  move=> vm2'' -> /= hval''.
  case: (hrec _ _ _ _ hval'' hws); first by rewrite /vars_lvals; clear -hsub; SvD.fsetdec.
  by move=> vm2' -> hval'; exists vm2'.
Qed.

Lemma valid_env_e S (wdb: enforce_defined_variables) gd env e s1 vm2 :
  valid_env S env (evm s1) vm2 ->
  Sv.Subset (read_e e) S.(X) ->
  sem_pexpr gd s1 e = sem_pexpr gd (with_vm s1 vm2) e.
Proof.
  move=> [heq hval] hX; apply: eq_on_sem_pexpr => //.
  move=> x hx; rewrite heq //; clear -hX hx; SvD.fsetdec.
Qed.

Lemma valid_env_es S (wdb: enforce_defined_variables) gd env es s1 vm2 :
  valid_env S env (evm s1) vm2 ->
  Sv.Subset (read_es es) S.(X) ->
  sem_pexprs gd s1 es = sem_pexprs gd (with_vm s1 vm2) es.
Proof.
  move=> [heq hval] hX; apply: eq_on_sem_pexprs => //.
  move=> x hx; rewrite heq //; clear -hX hx; SvD.fsetdec.
Qed.

Lemma get_PvarP ii e x : get_Pvar ii e = ok x -> e = Plvar x.
Proof. by case: e => //= -[? []] // [] ->. Qed.

Lemma get_PvarsP ii es xs : get_Pvars ii es = ok xs -> es = map Plvar xs.
Proof.
  elim: es xs => [ | e es hrec] xs /=.
  + by move=> [<-].
  by t_xrbindP => ? /get_PvarP -> ? /hrec -> <-.
Qed.

Lemma check_tyP ii xs tys :
  check_ty ii xs tys = ok tt -> all2 convertible tys (map (fun (x:var_i) => vtype x) xs).
Proof.
  rewrite /check_ty; t_xrbindP.
  elim: xs tys => [|x xs ih] [|ty tys] //= /andP [hc1 hc2].
  apply /andP; split.
  + by apply convertible_sym.
  by apply ih.
Qed.

(* TODO: Move this ? *)
Lemma app_sopn_truncate_val T ts (f:sem_prod ts (exec T)) vs r :
  app_sopn ts f vs = ok r ->
  exists vs', mapM2 ErrType truncate_val ts vs = ok vs'.
Proof.
  elim: ts f vs => [ | t ts hrec] f [ | v vs] //=; first by eauto.
  t_xrbindP => w hw /hrec [vs' ->].
  rewrite /truncate_val hw /=; eauto.
Qed.

Lemma spill_xP S ii x i env env' s vx vt vm :
  get_gvar (wdb:= true) gd (evm s) (mk_lvar x) = ok vx ->
  truncate_val (eval_atype (vtype x)) vx = ok vt ->
  Sv.Subset (read_gvar (mk_lvar x)) S.(X) ->
  valid_env S env (evm s) vm ->
  spill_x S.(get_spill) ii env x = ok (env', i) ->
  exists2 vm' : Vm.t, esem_i p' ev i (with_vm s vm) = ok (with_vm s vm') & valid_env S env' (evm s) vm'.
Proof using spill_prog_ok.
  rewrite /spill_x; t_xrbindP => hx htr hX [heq hval] sx hsx <- <-.
  assert (h := get_gvar_eq_on true gd hX heq).
  have [heqt hnin] := get_spillP hsx.
  exists vm.[sx <- vt].
  + rewrite /= -eq_globs /= -h hx /= htr /=.
    apply: write_var_eq_type; last by apply: truncate_val_DB htr.
    by rewrite heqt in htr; apply: truncate_val_has_type htr.
  split.
  + by move=> z hz; rewrite heq ?Vm.setP_neq //; apply/eqP => h1; apply hnin; rewrite h1.
  rewrite /mk_lvar /read_gvar /= in hX.
  move=> x' hin'; case: (v_var x =P x') => heqx.
  + subst x'; split; first by clear -hX; SvD.fsetdec.
    exists sx.
    + by apply: get_spill_ii hsx.
    rewrite Vm.setP_eq Vm.setP_neq; last by apply/eqP; clear -hnin hX; SvD.fsetdec.
    rewrite vm_truncate_val_eq; last by rewrite -heqt; apply: truncate_val_has_type htr.
    move/get_varP: hx => /= [?] hdef hcomp; subst vx.
    rewrite -heq; last by clear -hX; SvD.fsetdec.
    by apply: (truncate_val_subctype_eq htr); apply getP_subctype.
  case: (hval x'); first by clear -hin' heqx; SvD.fsetdec.
  move=> hIn [sx' hsx' hvm]; split => //; exists sx' => //.
  rewrite !Vm.setP_neq //; apply /eqP => heqsx; last by clear -hnin hIn heqsx; SvD.fsetdec.
  by subst sx'; apply/heqx/(get_spill_inj hsx (hsx' ii)).
Qed.

Lemma spill_esP S ii tys es c env env' s vs vs' vm :
  sem_pexprs (wdb := true) gd s es = ok vs ->
  mapM2 ErrType truncate_val (map eval_atype tys) vs = ok vs' ->
  Sv.Subset (read_es es) S.(X) ->
  valid_env S env (evm s) vm ->
  spill_es S.(get_spill) ii env tys es = ok (env', c) ->
  exists2 vm' : Vm.t, esem p' ev c (with_vm s vm) = ok (with_vm s vm') & valid_env S env' (evm s) vm'.
Proof using spill_prog_ok.
  rewrite /spill_es; t_xrbindP.
  move=> hse htr hX hval xs /get_PvarsP ? /check_tyP hc; subst es.
  elim: xs tys vs vs' env c s vm hc hse htr hX hval => [ | x xs hrec] [|ty tys] vs vs' env c s vm //=.
  + by move=> _ [<-] /= _ _ hval [<- <-]; exists vm.
  t_xrbindP => /andP [hc1 hc2] vx hx vxs hvxs <-; t_xrbindP.
  move=> vt htr hts htrs _; rewrite read_es_cons read_e_var.
  move=> hX hval [env1 ix] hix [env2 ixs] hixs /= ??.
  subst env2 c.
  rewrite (convertible_eval_atype hc1) in htr.
  case: (spill_xP hx htr _ hval hix); first by clear -hX; SvD.fsetdec.
  move=> mv1 hs1 hval1.
  case: (hrec _ _ _ _ _ _ _ hc2 hvxs htrs _ hval1 hixs); first by clear -hX; SvD.fsetdec.
  move=> vm' hs2 hval2; exists vm' => //=.
  by rewrite hs1 /= hs2.
Qed.

Lemma unspill_xP S ii x i env s vx vt vm :
  get_gvar (wdb := true) gd (evm s) (mk_lvar x) = ok vx ->
  truncate_val (eval_atype (vtype x)) vx = ok vt ->
  valid_env S env (evm s) vm ->
  unspill_x S.(get_spill) ii env x = ok i ->
  exists2 vm' : Vm.t, esem_i p' ev i (with_vm s vm) = ok (with_vm s vm') & valid_env S env (evm s) vm'.
Proof.
  rewrite /unspill_x;case: Sv_memP => // hin.
  t_xrbindP => hx htr [heq hval] sx hsx <-.
  have [heqt hnin] := get_spillP hsx.
  have [hxin [sx' hsx' heqx]] := hval _ hin.
  have := hsx' ii; rewrite hsx => -[?]; subst sx'.
  move: hx; rewrite /get_gvar /mk_lvar /= => /get_varP /= [? hd ?]; subst vx.
  have ? : (evm s).[x] = vt; last subst vt.
  + by apply: (truncate_val_subctype_eq htr); apply getP_subctype.
  have hvm : (vm.[x <- (evm s).[x]] =1 vm)%vm.
  + move=> z; rewrite Vm.setP; case: eqP => // ?; subst z.
    rewrite  vm_truncate_val_eq; first by apply heq.
    by apply: truncate_val_has_type htr.
  exists vm.[x <- (evm s).[x]].
  + rewrite /= /get_gvar /= /get_var /= -heqx -(heq _ hxin) hd /= htr /=.
    apply: write_var_eq_type; first by apply: truncate_val_has_type htr.
    by apply: truncate_val_DB htr.
  split.
  + by move=> z hz; rewrite hvm; apply heq.
  move=> x' hin'; have [? [sx1 hsx1i hsx1]]:= hval _ hin'; split => //.
  by exists sx1 => //; rewrite (hvm x') (hvm sx1).
Qed.

Lemma unspill_esP S ii tys es c env s vs vs' vm :
  sem_pexprs (wdb := true) gd s es = ok vs ->
  mapM2 ErrType truncate_val (map eval_atype tys) vs = ok vs' ->
  valid_env S env (evm s) vm ->
  unspill_es S.(get_spill) ii env tys es = ok c ->
  exists2 vm' : Vm.t, esem p' ev c (with_vm s vm) = ok (with_vm s vm') & valid_env S env (evm s) vm'.
Proof.
  rewrite /unspill_es; t_xrbindP.
  move=> hse htr hval xs /get_PvarsP ? /check_tyP hc; subst es.
  elim: xs tys vs vs' c s vm hc hse htr hval => [ | x xs hrec] [|ty tys] vs vs' c s vm //=.
  + by move=> _ [<-] /= _ hval [<-]; exists vm => //; constructor.
  t_xrbindP => /andP [hc1 hc2] vx hx vxs hvxs <-; t_xrbindP.
  move=> vt htr hts htrs _ hval ix hix ixs hixs /= <-.
  rewrite (convertible_eval_atype hc1) in htr.
  have [mv1 hs1 hval1] := unspill_xP hx htr hval hix.
  have [vm' hs2 hval2] := hrec _ _ _ _ _ _ hc2 hvxs htrs hval1 hixs.
  by exists vm' => //=; rewrite hs1 /= hs2.
Qed.

Lemma lower_sopnP s1 s2 ii tag o xs es S env env' c vm:
  is_Odeclassify o = None ->
  sem_sopn gd o s1 xs es = ok s2 →
  spill_i (get_spill S) env (MkI ii (Copn xs tag o es)) = ok (env', c) →
  Sv.Subset (vars_I (MkI ii (Copn xs tag o es))) (X S) →
  valid_env S env (evm s1) vm →
  exists2 vm' : Vm.t, esem p' ev c (with_vm s1 vm) = ok (with_vm s2 vm') & valid_env S env' (evm s2) vm'.
Proof using dc spill_prog_ok.
    rewrite /sem_sopn; t_xrbindP=> ho vs ves hes hex hws /=.
  rewrite vars_I_opn.
  case: is_spill_opP ho hex => [[s tys]|{}o] ho hex; last first.
  + move=> [<- <-] hX hval.
    rewrite (valid_env_es true gd hval) in hes; last by SvD.fsetdec.
    case: (update_lvsP hval hws); first by SvD.fsetdec.
    move=> vm' hws' hval'; exists vm' => //=.
    by rewrite -eq_globs /sem_sopn hes /= hex /= hws' ho.
  move: hex; rewrite /exec_sopn /=; t_xrbindP => ? h ?; subst vs.
  have [vs' hvs' {h} ] := app_sopn_truncate_val h.
  have ? : s2 = s1; last subst s2.
  + by case: xs hws => // -[->].
  case: s ho => _.
  + move=> hspill hX hval.
    by apply: (spill_esP hes hvs' _ hval hspill); SvD.fsetdec.
  t_xrbindP => c' hunspill <- ? hX hval; subst c'.
  by apply: (unspill_esP hes hvs' hval hunspill).
Qed.

Lemma valid_env_sub S env1 env2 vm vm' :
  Sv.Subset env1 env2 -> valid_env S env2 vm vm' -> valid_env S env1 vm vm'.
Proof. move=> hsub [heq hval]; split => // x hx; apply hval; clear -hsub hx; SvD.fsetdec. Qed.

Lemma merge_env_sub_l env1 env2 : Sv.Subset (merge_env env1 env2) env1.
Proof. rewrite /merge_env; clear; SvD.fsetdec. Qed.

Lemma merge_env_sub_r env1 env2 : Sv.Subset (merge_env env1 env2) env2.
Proof. rewrite /merge_env; clear; SvD.fsetdec. Qed.

Lemma wloopP f ii c1 c2 n env ec:
    wloop f ii c1 c2 n env = ok ec →
    ∃ env0 env2,
      [/\ Sv.Subset env0 env,
          f env0 c1 = ok (ec.1, ec.2.1),
          f ec.1 c2 = ok (env2, ec.2.2),
          Sv.Subset env0 env2 &
          wloop f ii c1 c2 n env0 = ok ec].
Proof.
  elim: n env => // n ih env /=.
  t_xrbindP => -[env1 c1'] /= h1 [env2 c2'] /= h2.
  case: (boolP (Sv.subset env env2)).
  + move=> hsub [<-]; exists env, env2; split => //.
    + by apply/SvD.F.subset_iff.
    by rewrite h1 /= h2 /= hsub.
  move=> _ /ih {h1 h2 env1} [env0 [env2' [hsub1 hf1 hf2 hsub2 heq]]].
  exists env0, env2'; split => //.
  + by have := @merge_env_sub_l env env2; clear -hsub1; SvD.fsetdec.
  rewrite hf1 /= hf2 /=.
  by move/SvD.F.subset_iff: hsub2 => ->; case: (ec) => ? [].
Qed.

Lemma loopP f ii c n env env' c':
  loop f ii c n env = ok (env', c') ->
  exists env1,
    [/\ Sv.Subset env' env,
        f env' c = ok (env1, c'),
        Sv.Subset env' env1 &
        loop f ii c n env' = ok (env', c')].
Proof.
  elim: n env=> //= n hrec env; t_xrbindP => -[env1 c0] hc /=.
  case: (boolP (Sv.subset env env1)).
  + move=> hsub [<- <-]; exists env1; split => //.
    + by apply/SvD.F.subset_iff.
    by rewrite hc /= hsub.
  move=> _ /hrec {hc c0} [env0 [hsub1 hc hsub2 heq]].
  exists env0; split => //.
  + by have := @merge_env_sub_l env env1; clear -hsub1; SvD.fsetdec.
  by rewrite hc /=; move/SvD.F.subset_iff: hsub2 => ->.
Qed.

Lemma init_map_ty fi toS x sx :
  let: (m, _) := init_map fresh_var_ident spill_to_mmx fi toS in
  Mvar.get m x = Some sx -> vtype x = vtype sx.
Proof.
  have : Mvar.get (Mvar.empty var) x = Some sx -> vtype x = vtype sx by done.
  rewrite /init_map Sv.fold_spec.
  elim: (Sv.elements toS) (Mvar.empty var) 0%uint63 => [ | y ys hrec] //= m count hm.
  by apply hrec; rewrite Mvar.setP; case: eqP => [-> [<-]| ] .
Qed.

Lemma check_mapP m X :
  (check_map m X).1 ->
  (forall x sx, Mvar.get m x = Some sx -> ~Sv.In sx X) /\
  (forall x sx y sy, Mvar.get m x = Some sx -> Mvar.get m y = Some sy -> sx = sy -> x = y).
Proof.
  clear; rewrite /check_map Mvar.foldP.
  set test := (f in foldl f _ _).
  have fold_false : forall els X', (foldl test (false, X') els).1 = false.
  + by elim => // -[x sx] els hrec X'; apply hrec.
  have h : forall els X' D,
    (foldl test (true, X') els).1 ->
    Sv.Subset X X' ->
    (forall x sx, (x, sx) \in els -> Mvar.get m x = Some sx) ->
    (forall x, Mvar.get m x <> None -> (Sv.mem x D) || (x \in unzip1 els)) ->
    (forall x sx, Sv.In x D -> Mvar.get m x = Some sx -> ~Sv.In sx X /\ Sv.In sx X') ->
    (forall x sx y sy, Sv.In x D -> Sv.In y D -> Mvar.get m x = Some sx -> Mvar.get m y = Some sy -> sx = sy -> x = y) ->
    (forall x sx, Mvar.get m x = Some sx -> ~Sv.In sx X) /\
    (forall x sx y sy, Mvar.get m x = Some sx -> Mvar.get m y = Some sy -> sx = sy -> x = y).
  + elim => //= [ | [z sz] els hrec] X' D.
    + move=> _ hsub hEin hgetin hget1 hget2; split.
      + move=> x sx hget; case: (hget1 _ _ _ hget) => //; apply /Sv_memP.
        by have := hgetin x; rewrite in_nil orbF; apply; rewrite hget.
      move=> x sx y sy hgetx hgety; apply hget2 => //; apply/Sv_memP.
      + by have := hgetin x; rewrite in_nil orbF; apply; rewrite hgetx.
      by have := hgetin y; rewrite in_nil orbF; apply; rewrite hgety.
    rewrite {2}/test /=; case: Sv_memP; first by rewrite fold_false.
    move=> hszH' {}/hrec hrec hsub hEin hgetin hget1 hget2.
    apply: (hrec (Sv.add z D)).
    + by clear -hsub; SvD.fsetdec.
    + by move=> x sx hx; apply hEin; rewrite in_cons hx orbT.
    + move=> x /hgetin; rewrite in_cons Sv_mem_add.
      by move=> /or3P [] ->; rewrite //= orbT.
    + move=> x sx hx hgetx.
      case: (x =P z) => hxz.
      + subst z; move: hgetx; rewrite (hEin x sz) ?in_cons ?eqxx // => -[?]; subst sz.
        by clear -hszH' hsub; SvD.fsetdec.
      by case: (hget1 _ _ _ hgetx); clear -hx hxz; SvD.fsetdec.
    move=> x sx y sy hinx hiny hgetx hgety.
    case: (Sv_memP x D) => hxD.
    + case: (Sv_memP y D) => hyD; first by apply hget2.
      have ? : y = z by clear -hiny hyD; SvD.fsetdec.
      move=> ?; subst y sy; have [??] := hget1 _ _ hxD hgetx.
      by move: hgety; rewrite (hEin z sz) ?in_cons ?eqxx // => -[?]; subst sz.
    have ? : x = z by clear -hinx hxD; SvD.fsetdec.
    move=> ?; subst x sx.
    case: (Sv_memP y D) => hyD; last by clear -hiny hyD; SvD.fsetdec.
    have [??] := hget1 _ _ hyD hgety.
    by move: hgetx; rewrite (hEin z sz) ?in_cons ?eqxx // => -[?]; subst sz.

  move=> hf; apply (h _ X Sv.empty hf) => //=.
  + by move=> x sx /Mvar.elementsP.
  + move=> x /=; case heq: (Mvar.get m x) => [ sx | //] _.
    by move/(Mvar.elementsP (x, sx)): heq; apply map_f.
  + by clear; SvD.fsetdec. + by clear; SvD.fsetdec.
Qed.

Lemma lower_get_spillP fi toS X m count :
  init_map fresh_var_ident spill_to_mmx fi toS = (m, count) ->
  let get_spill := lower_spill.get_spill m in
  (check_map m X).1 ->
  ∀ (ii : instr_info) (x sx : var), get_spill ii x = ok sx → vtype x = vtype sx ∧ ¬ Sv.In sx X.
Proof.
  move=> /= ok_m /check_mapP [hget _] ii x sx; rewrite /lower_spill.get_spill.
  have := @init_map_ty fi toS x.
  rewrite ok_m.
  by case: Mvar.get (hget x) => // sx' /(_ _ erefl) ? /(_ _ erefl) -> /ok_inj <-.
Qed.

Lemma lower_get_spill_ii m :
  let get_spill := lower_spill.get_spill m in
  ∀ (ii : instr_info) (x sx : var), get_spill ii x = ok sx → ∀ ii' : instr_info, get_spill ii' x = ok sx.
Proof. by rewrite /lower_spill.get_spill => ii x sx hx ii'; case: Mvar.get hx. Qed.

Lemma lower_get_spill_inj fi toS X m count :
  init_map fresh_var_ident spill_to_mmx fi toS = (m, count) ->
  let get_spill := lower_spill.get_spill m in
  (check_map m X).1 ->
  ∀ (ii ii' : instr_info) (x x' sx : var), get_spill ii x = ok sx → get_spill ii' x' = ok sx → x = x'.
Proof.
  move=> ok_m /= /check_mapP [_ hget] ii ii' x x' sx.
  rewrite /lower_spill.get_spill.
  have := hget x _ x' _.
  by case: Mvar.get => // sx1; case: Mvar.get => // sx2 /(_ _ _ erefl erefl) h [?] [?]; apply h; subst.
Qed.

Section IT.

Import ITree.

Context
  {E E0 : Type -> Type}
  {wE : with_Error E E0}
  {sD : Declassify_subevent E0}
  {rE : EventRels E0}
  {rE_decl_eq : EventRels_decl_eq rE}.

Definition st_ve S env := st_rel (valid_env S) env.

Definition check_es_st_ve S (env : spill_env) (es1 es2 : pexprs) env' :=
  [/\ Sv.Subset env' env, es1 = es2 & Sv.Subset (read_es es1) (X S)].

Definition check_lvals_st_ve S (env : spill_env) (xs1 xs2 : lvals) env' :=
  [/\ Sv.Subset env' (update_lvs env xs1), xs1 = xs2 & Sv.Subset (vars_lvals xs1) (X S)].

Lemma check_esP_R_st_ve S env es1 es2 env' :
  check_es_st_ve S env es1 es2 env' → ∀ s1 s2, st_rel (valid_env S) env s1 s2 -> st_rel (valid_env S) env' s1 s2.
Proof. by move=> [? _ _]; apply st_rel_weaken => ??; apply valid_env_sub. Qed.

Definition checker_st_ve S : Checker_e (st_rel (valid_env S)) :=
  {| check_es := check_es_st_ve S;
     check_lvals := check_lvals_st_ve S;
     check_esP_rel := @check_esP_R_st_ve S|}.

Lemma checker_st_veP S : Checker_eq p p' (checker_st_ve S).
Proof using spill_prog_ok.
  constructor.
  + move=> wdb _ d es1 es2 d' /wdb_ok_eq <- [_ <- hsub] s t vs /st_relP [-> /= hval].
    by rewrite (valid_env_es wdb gd hval hsub) eq_globs => ->; eexists; eauto.
  move=> wdb _ d xs1 xs2 d' /wdb_ok_eq <- [ hsub1 <- hsub] vs s t s' /st_relP [-> /= hval] hw.
  have [vm2 hw' hval'] := update_lvsP hval hw hsub.
  rewrite -eq_globs; exists (with_vm s' vm2) => //.
  split => //; apply: valid_env_sub hsub1 hval'.
Qed.
#[local] Hint Resolve checker_st_veP : core.

(* FIXME: this is only used in the next lemma; should it be inlined? *)
Local Lemma is_spill_op_is_Odeclassify o a :
  is_Odeclassify o = Some a -> is_spill_op o = None.
Proof. by case: o => [[]||]. Qed.

Lemma it_lower_spill_fdP fn :
  wiequiv_f p p' ev ev (rpreF (eS:= eq_spec)) fn fn (rpostF (eS:=eq_spec)).
Proof using spill_prog_ok rE_decl_eq.
  apply wequiv_fun_ind => {}fn _ fs _ [<- <-] fd hget.
  have spillok : map_cfprog_name (spill_fd fresh_var_ident spill_to_mmx) (p_funcs p) = ok (p_funcs p').
  + by move: spill_prog_ok; rewrite /spill_prog; t_xrbindP => ? ? <-.
  have [fd' hfd'1 hfd'2] := get_map_cfprog_name_gen spillok hget.
  exists fd' => // {hget hfd'2}.
  move: hfd'1; rewrite /spill_fd; case: ifP.
  + move=> _ [<-] /= s hinit.
    exists s.
    + by move: hinit; rewrite /initialize_funcall /= eq_p_extra.
    exists (st_eq tt), (st_eq tt); split => //.
    + by apply/wequiv_rec_st_eq/eq_globs.
    by apply st_eq_finalize.
  case ok_m: init_map => [ m _count ].
  t_xrbindP => _.
  set get_spill' := lower_spill.get_spill m.
  move=> hcm [env c'] hcc' <- /=.
  set S := {| get_spill     := get_spill';
               X             := vars_fd _;
               get_spillP    := lower_get_spillP ok_m hcm;
               get_spill_ii  := @lower_get_spill_ii m;
               get_spill_inj := lower_get_spill_inj ok_m hcm |}.
  move=> s hinit; exists s.
  + by move: hinit; rewrite /initialize_funcall /= eq_p_extra.
  exists (st_ve S Sv.empty), (st_ve S env); split => //.
  + by split => //; split => // ? /Sv_memP.
  2: {
    apply wrequiv_weaken with (st_eq_on (vars_l (f_res fd))) eq => //.
    move=> ?? [??[h ?]]; split => //.
    + by apply: eq_onI h; rewrite /X /= /vars_fd /=; clear; SvD.fsetdec.
    by apply st_eq_on_finalize.
  }
  have : Sv.Subset (vars_c (f_body fd)) (X S).
  + by rewrite /X /= /vars_fd /=; clear; SvD.fsetdec.
  move: Sv.empty env c' hcc'.
  change get_spill' with (get_spill S).
  move: S => S.
  clear hinit s ok_m hcm get_spill' m fd' spillok fs fn.
  set Pi := fun i => forall env env' c', spill_i (get_spill S) env i = ok (env', c') ->
        Sv.Subset (vars_I i) (X S) → wequiv_rec p p' ev ev eq_spec (st_ve S env) [::i] c' (st_ve S env').
  set Pr := fun i => forall ii, Pi (MkI ii i).
  set Pc := fun c => forall env env' c', spill_c (spill_i (get_spill S)) env c = ok (env', c') ->
        Sv.Subset (vars_c c) (X S) → wequiv_rec p p' ev ev eq_spec (st_ve S env) c c' (st_ve S env').
  move: (f_body fd) => {fd}; apply (cmd_rect (Pr:=Pr) (Pi:=Pi) (Pc:=Pc)) => //.
  + by move=> ??? /= [<- <-] _; apply wequiv_nil.
  + move=> > hi hc env env' c2 /=.
    t_xrbindP => -[envi i'] hi' [envc c'] hc' /= <- <-; rewrite vars_c_cons => hsub.
    rewrite -cat1s; apply wequiv_cat with (st_ve S envi).
    + by apply hi => //; clear -hsub; SvD.fsetdec.
    by apply hc => //; clear -hsub; SvD.fsetdec.
  + move=> x tg ty e ii env env' c' [<- <-]; rewrite vars_I_assgn /vars_lval => hsub.
    apply wequiv_assgn_rel_eq_R with (checker_st_ve S) env => //.
    + by split => //; rewrite /read_es /= read_eE; clear -hsub; SvD.fsetdec.
    by split => //; rewrite /vars_lvals /read_rvs /vrvs /= read_rvE vrv_recE; clear -hsub; SvD.fsetdec.
  + move=> xs tg o es ii env env' c' hspill hsub.
    case ho: (is_Odeclassify o) => [a|].
    + move: ho hspill => /is_spill_op_is_Odeclassify /= -> [??]; subst env' c'.
      rewrite /vars_I /read_I /= read_esE in hsub.
      apply wequiv_opn_rel_eq with (checker_st_ve S) env => //.
      + exact: EventRels_decl_recCall. (* TODO why can't this be inferred? it is inferred properly in psem *)
      + split=> //; SvD.fsetdec.
      + split=> //; rewrite /vars_lvals; SvD.fsetdec.
    apply wequiv_opn_esem; first by rewrite ho.
    move=> s t s' /st_relP [-> /= hval] hop.
    have [vm2 ??] := lower_sopnP ho hop hspill hsub hval.
    by exists (with_vm s' vm2).
  + move=> x sc es ii env env' c' [<- <-]; rewrite vars_I_syscall => hsub.
    apply wequiv_syscall_rel_eq with (checker_st_ve S) env => //.
    + by split => //; clear -hsub; SvD.fsetdec.
    split => //; clear -hsub; SvD.fsetdec.
  + move=> a ii env env' c' [<- <-] hsub.
    by apply wequiv_noassert.
  + move=> e c1 c2 hc1 hc2 ii env env' c' /=; t_xrbindP.
    move=> [env1 c1'] hc1' [env2 c2'] hc2' <- <-.
    rewrite vars_I_if => hsub.
    apply wequiv_if_rel_eq with (checker_st_ve S) env env1 env2 => //.
    + by split => //; rewrite /read_es /= read_eE; clear -hsub; SvD.fsetdec.
    + by move=> ??; apply/valid_env_sub/merge_env_sub_l.
    + by move=> ??; apply/valid_env_sub/merge_env_sub_r.
    + by apply hc1 => //; clear -hsub; SvD.fsetdec.
    by apply hc2 => //; clear -hsub; SvD.fsetdec.
  + move=> i d lo hi c hc ii env env' c2 /=; t_xrbindP.
    move=> [env1 c'] /loopP [env2 [hsub1 hc' hsub2 _]] <- <-.
    rewrite vars_I_for => hsub => /=.
    apply wequiv_for_rel_eq with (checker_st_ve S) env1 env1 => //=.
    + split => //; first by clear -hsub1; SvD.fsetdec.
      by rewrite /read_es /= !read_eE; clear -hsub; SvD.fsetdec.
    + split => //.
      + by rewrite /update_lvs /=; clear -hsub1; SvD.fsetdec.
      rewrite /vars_lvals /read_rvs /vrvs /=; clear -hsub; SvD.fsetdec.
    apply wequiv_weaken with (st_ve S env1) (st_ve S env2) => //.
    + by apply st_rel_weaken => ??; apply valid_env_sub.
    apply hc => //; clear -hsub; SvD.fsetdec.
  + move=> a c e ii' c' hc hc' ii env env' c_ /=; t_xrbindP.
    move=> [env1 [c2 c2']] /wloopP [env2] [env3] [/= hsub2 hc2 hc2' hsub23 _ <- <-].
    rewrite vars_I_while => hsub.
    apply wequiv_weaken with (st_ve S env2) (st_ve S env1) => //.
    + by apply st_rel_weaken => ??; apply valid_env_sub.
    apply wequiv_while_rel_eq with (checker_st_ve S) env1 => //.
    + by split => //; rewrite /read_es /= read_eE; clear -hsub; SvD.fsetdec.
    + by apply hc => //; clear -hsub; SvD.fsetdec.
    apply wequiv_weaken with (st_ve S env1) (st_ve S env3) => //.
    + by apply st_rel_weaken => ??; apply valid_env_sub.
    by apply hc' => //; clear -hsub; SvD.fsetdec.
  move=> xs f es ii env env' _ [<- <-]; rewrite vars_I_call => hsub.
  apply wequiv_call_rel_eq with (checker_st_ve S) env => //.
  + split => //; clear -hsub; SvD.fsetdec.
  + split => //; clear -hsub; SvD.fsetdec.
  move=> fs fs' <-; exact/wequiv_fun_rec.
Qed.

End IT.

End WITH_PARAMS.
