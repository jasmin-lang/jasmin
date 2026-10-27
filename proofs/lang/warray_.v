(* * Syntax and semantics of the Jasmin source language *)

(* ** Imports and settings *)
From elpi.apps Require Import derive.std.
From HB Require Import structures.
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype div ssralg.
From mathcomp Require Import word_ssrZ.
From Coq Require Export ZArith Setoid Morphisms.
Require Import xseq.
Require Export utils gen_map type word memory_model.
Import Utf8 ZArith Lia.

#[only(eqbOK)] derive
Variant arr_access :=
  | AAdirect
  | AAscale.

HB.instance Definition _ := hasDecEq.Build arr_access arr_access_eqb_OK.

Local Open Scope Z_scope.

Definition mk_scale (aa:arr_access) ws :=
  if aa is AAscale then wsize_size ws else 1.

Module WArray.

  Record array (s:Z) :=
    { arr_data : Mz.t u8 }.

  Definition empty (s:Z) : array s :=
    {| arr_data := Mz.empty _ |}.

  #[ local ]
  Notation pointer := Z.

  (* We set the priority to 1, so that memory_model.Pointer is selected by
     default.
  *)
#[global]
  Instance PointerZ : pointer_op pointer | 1.
  Proof.
    refine {| add x y := (x + y)%Z
            ; sub x y := (x - y)%Z
            ; p_to_z x := x        |}.
    - abstract (move => /= ??; ring).
    - abstract (move => /= ???; ring).
    - abstract (move => /= ?; ring).
  Defined.

  Lemma addE x y : add x y = (x + y)%Z.
  Proof. by []. Qed.

  Lemma subE x y : sub x y = (x - y)%Z.
  Proof. by []. Qed.

  Lemma p_to_zE x : p_to_z x = x.
  Proof. by []. Qed.

  Global Opaque PointerZ.

  Section WITH_POINTER_DATA.
  Context {pd: PointerData}.

  Lemma is_align_scale (i:pointer) ws : is_align (i * mk_scale AAscale ws)%Z ws.
  Proof. by rewrite is_alignE /mk_scale /= Z_mod_mult. Qed.

  Lemma arr_is_align i ws :
    is_align (wrepr Uptr i) ws = is_align i ws.
  Proof.
    by rewrite !is_alignE [in RHS]p_to_zE memory_model.p_to_zE wunsigned_repr mod_wbase_wsize_size.
  Qed.

  Section CM.
    Variable (s:Z).

    Definition in_bound (_:array s) i := (0 <=? i) && (i <? s).

    Lemma in_boundP m i : reflect (0 <= i < s) (in_bound m i).
    Proof. by apply (iffP andP); rewrite !zify. Qed.

    Definition is_init (m:array s) (i:pointer) :=
      match Mz.get m.(arr_data) i with
      | Some _ => true
      | None   => false
      end.

    (* The [len] cells from [lo] are all initialised. *)
    Definition all_init (m:array s) (lo len:Z) := all (is_init m) (ziota lo len).

    Definition is_initb (m:array s) (i:pointer) :=
      match Mz.get m.(arr_data) i with
      | Some w => (w == wrepr U8 (-1))
      | None   => false
      end.

    (* In the total mode a cell that is out of bounds or not initialised reads
       as 0, and a write out of bounds is ignored. *)
    Definition get8 (sm : SemMode) (m:array s) (i:pointer) :=
      if is_total (sm := sm) then
        ok (if in_bound m i then odflt 0%w (Mz.get m.(arr_data) i) else 0%w)
      else
        Let _ := assert (in_bound m i) ErrOob in
        Let _ := assert (is_init m i) ErrAddrUndef in
        ok (odflt 0%w (Mz.get m.(arr_data) i)).

    Definition set8 (sm : SemMode) (m:array s) (i:pointer) (v:u8) : result _ (array s):=
      if is_total (sm := sm) then
        ok (if in_bound m i then {| arr_data := Mz.set m.(arr_data) i v |} else m)
      else
        Let _ := assert (in_bound m i) ErrOob in
        ok {| arr_data := Mz.set m.(arr_data) i v |}.

    Lemma get8_partial m i :
      get8 partial m i =
        Let _ := assert (in_bound m i) ErrOob in
        Let _ := assert (is_init m i) ErrAddrUndef in
        ok (odflt 0%w (Mz.get m.(arr_data) i)).
    Proof. by []. Qed.

    Lemma get8_total m i :
      get8 total m i = ok (if in_bound m i then odflt 0%w (Mz.get m.(arr_data) i) else 0%w).
    Proof. by []. Qed.

    Lemma set8_partial m i v :
      set8 partial m i v =
        Let _ := assert (in_bound m i) ErrOob in ok {| arr_data := Mz.set m.(arr_data) i v |}.
    Proof. by []. Qed.

    Lemma set8_total m i v :
      set8 total m i v = ok (if in_bound m i then {| arr_data := Mz.set m.(arr_data) i v |} else m).
    Proof. by []. Qed.

    Lemma valid8P m i w : reflect (exists m', set8 partial m i w = ok m') (in_bound m i).
    Proof.
      by (rewrite set8_partial; case: in_bound => /=; constructor); [eexists; eauto | move=> []].
    Qed.

    Lemma get_valid8 m i w : get8 partial m i = ok w -> in_bound m i.
    Proof. by rewrite get8_partial; t_xrbindP. Qed.

    (* [in_bound] depends on the length only, not on the contents. *)
    Lemma valid8_set sm m i w m' i' : set8 sm m i w = ok m' -> in_bound m' i' = in_bound m i'.
    Proof. by []. Qed.

    Lemma get_noerrty sm m p e : get8 sm m p = Error e -> e <> ErrType.
    Proof. rewrite /get8 /assert. repeat case: ifP => _ //=; congruence. Qed.

    Lemma set_noerrty sm m p e w : set8 sm m p w = Error e -> e <> ErrType.
    Proof. rewrite /set8 /assert. repeat case: ifP => _ //=; congruence. Qed.

    Lemma set8P m i w i' m' :
      set8 partial m i w = ok m' ->
      get8 partial m' i' = if i == i' then ok w else get8 partial m i'.
    Proof.
      rewrite !get8_partial => /[dup] /valid8_set ->.
      rewrite set8_partial; t_xrbindP => hb <-.
      case heq: in_bound => //=; last by case: eqP => // h;move: heq; rewrite -h hb.
      by rewrite /is_init /= Mz.setP; case: eqP.
    Qed.

    Lemma get_total_ok m i : is_ok (get8 total m i).
    Proof. by rewrite get8_total. Qed.

    Lemma set_total_ok m i w : is_ok (set8 total m i w).
    Proof. by rewrite set8_total. Qed.

    Lemma get_totalE m i w : get8 partial m i = ok w -> get8 total m i = ok w.
    Proof. by rewrite get8_partial get8_total; t_xrbindP => hb _ <-; rewrite hb. Qed.

    Lemma set_totalE m i w m' : set8 partial m i w = ok m' -> set8 total m i w = ok m'.
    Proof. by rewrite set8_partial set8_total; t_xrbindP => hb <-; rewrite hb. Qed.

    Lemma set8P_total m i w i' m' :
      set8 total m i w = ok m' ->
      get8 total m' i' = if (i == i') && in_bound m i then ok w else get8 total m i'.
    Proof.
      rewrite set8_total => -[<-].
      case hb : (in_bound m i); last by rewrite andbF.
      rewrite andbT !get8_total /= Mz.setP; case: eqP => [<- | _] //.
      by move: hb; rewrite /in_bound => ->.
    Qed.

    Lemma valid8_set_dom m i : in_bound m i -> in_bound m i.
    Proof. by []. Qed.

    Lemma set_dom_set m i w m' i' : set8 total m i w = ok m' -> in_bound m' i' = in_bound m i'.
    Proof. by []. Qed.

    Lemma get_set_total_invalid m i w m' i' :
      set8 total m i w = ok m' -> ~~ in_bound m i -> get8 partial m' i' = get8 partial m i'.
    Proof. by rewrite set8_total => -[<-] /negbTE ->. Qed.

    Lemma get8_is_totalE sm1 sm2 m i :
      is_total (sm := sm1) = is_total (sm := sm2) -> get8 sm1 m i = get8 sm2 m i.
    Proof. by rewrite /get8 => ->. Qed.

    Lemma set8_is_totalE sm1 sm2 m i w :
      is_total (sm := sm1) = is_total (sm := sm2) -> set8 sm1 m i w = set8 sm2 m i w.
    Proof. by rewrite /set8 => ->. Qed.

    Global Instance array_CM : coreMem pointer (array s) := {|
      memory_model.get := get8;
      memory_model.set := set8;
      memory_model.valid8 := in_bound;
      memory_model.valid8_set := @valid8_set;
      memory_model.setP := set8P;
      memory_model.valid8P := valid8P;
      memory_model.get_valid8 := get_valid8;
      memory_model.get_total_ok := get_total_ok;
      memory_model.set_total_ok := set_total_ok;
      memory_model.get_totalE := get_totalE;
      memory_model.set_totalE := set_totalE;
      memory_model.setP_total := set8P_total;
      memory_model.valid8_set_total := @valid8_set total;
      memory_model.valid8_set_dom := valid8_set_dom;
      memory_model.set_dom_set := set_dom_set;
      memory_model.get_set_total_invalid := get_set_total_invalid;
      memory_model.get_is_totalE := get8_is_totalE;
      memory_model.set_is_totalE := set8_is_totalE;
    |}.

    Lemma is_ok_get8 m i : is_ok (get8 partial m i) = in_bound m i && is_init m i.
    Proof. by rewrite get8_partial; case: in_bound; case: is_init. Qed.

    Definition in_range (i:pointer) (ws:wsize) :=
      ((0 <=? i) && (i + wsize_size ws <=? s))%Z.

    Lemma in_rangeP i ws:
      reflect (0 <= i /\ i + wsize_size ws <= s)%Z (in_range i ws).
    Proof.
      rewrite /in_range; case: andP => h; constructor; move: h; rewrite !zify; nia.
    Qed.

    Lemma validw_in_range m al i ws : validw m al i ws = (is_aligned_if al i ws && in_range i ws).
    Proof.
      apply (sameP (validwP m al i ws)).
      apply (iffP andP).
      + move=> [] ? /in_rangeP ?;split => // k hk.
        by rewrite -valid8_validw /valid8 /= /in_bound !zify !addE; lia.
      move=> [] ? h; split => //; apply /in_rangeP.
      move: (wsize_size_pos ws) (h 0) (h (wsize_size ws - 1)).
      by rewrite add_0 addE -!valid8_validw /array_CM /valid8 /in_bound !zify; lia.
    Qed.

    (* A read succeeds exactly when the access is valid and every cell it
       reads is initialised. *)
    Lemma validr_validw_init m al i ws :
      validr m al i ws = validw m al i ws && all (is_init m) (ziota i (wsize_size ws)).
    Proof.
      rewrite /validr /validw (ziota_shift i) all_map -andbA.
      f_equal; rewrite -all_predI; apply eq_all => k /=.
      by rewrite is_ok_get8 addE.
    Qed.

  End CM.

  (* The accesses below follow the mode of [get8]/[set8]. *)
  Section MODE.

  Context {sm : SemMode}.

  Definition get len al (aa: arr_access) ws (a: array len) (i: Z) :=
    CoreMem.read a al (i * mk_scale aa ws)%Z ws.

  Definition set {len ws} (a: array len) al aa i (v: word ws) : exec (array len) :=
    CoreMem.write a al (i * mk_scale aa ws)%Z v.

  Definition fcopy ws len (a t: WArray.array len) i j :=
    foldM (fun i t =>
             Let w := get Unaligned AAscale ws a i in set t Unaligned AAscale i w) t
      (ziota i j).

  Definition copy ws n (a:array (arr_size ws n)) :=
    fcopy ws a (WArray.empty _) 0 n.

  End MODE.

  (* An array read succeeds exactly when all the cells it reads are in bounds
     and initialised. *)
  Lemma is_ok_get ws len (t : array len) i :
    is_ok (get (sm := partial) Unaligned AAscale ws t i)
    = all (fun k => in_bound t (i * wsize_size ws + k)%Z
                    && is_init t (i * wsize_size ws + k)%Z)
          (ziota 0 (wsize_size ws)).
  Proof.
  rewrite /get /CoreMem.read /assert /is_aligned_if /mk_scale.
  have heq : forall k,
    memory_model.get t (add (i * wsize_size ws)%Z k) = get8 partial t (i * wsize_size ws + k)%Z.
  + by move=> k; rewrite addE.
  have -> :
    all (fun k => in_bound t (i * wsize_size ws + k)%Z
                  && is_init t (i * wsize_size ws + k)%Z)
        (ziota 0 (wsize_size ws))
    = is_ok (mapM (fun k => memory_model.get t (add (i * wsize_size ws)%Z k))
                  (ziota 0 (wsize_size ws))).
  + by rewrite is_ok_mapM; apply: eq_all => k; rewrite heq is_ok_get8.
  by case: mapM.
  Qed.

  Definition fill_aux len : seq u8 → exec (pointer * array len) :=
    foldM (λ w it,
        Let t := set it.2 Aligned AAscale it.1 w in
         ok (it.1 + 1, t))
      (0%Z, empty len).

  Definition fill len (bytes: seq u8) : exec (array len) :=
    Let _ := assert (size bytes == Z.to_nat len) ErrType in
    Let it := fill_aux len bytes in
    ok it.2.

  (* A sub-array takes only the cells of [a] that lie in its bounds [0, lena):
     out of bounds, as with [get8] and [set8], nothing is read or written. *)
  Definition get_in_bounds lena (a:Mz.t u8) k :=
    if (0 <=? k) && (k <? lena) then Mz.get a k else None.

  Definition get_sub_data lena (aa:arr_access) ws len (a:Mz.t u8) i :=
     let size := arr_size ws len in
     let start := (i * mk_scale aa ws)%Z in
     foldr (fun i data =>
       match get_in_bounds lena a (start + i) with
       | None => Mz.remove data i
       | Some w => Mz.set data i w
       end) (Mz.empty _) (ziota 0 size).

  Definition set_sub_data lena (aa:arr_access) ws len (a:Mz.t u8) i (b:Mz.t u8) :=
    let size := arr_size ws len in
    let start := (i * mk_scale aa ws)%Z in
    foldr (fun i data =>
      let k := (start + i)%Z in
      if (0 <=? k) && (k <? lena) then
        match Mz.get b i with
        | None => Mz.remove data k
        | Some w => Mz.set data k w
        end
      else data) a (ziota 0 size).

  Section MODE_SUB.

  Context {sm : SemMode}.

  Definition get_sub lena (aa:arr_access) ws len (a:array lena) i : exec (array (arr_size ws len)) :=
     let size := arr_size ws len in
     let start := (i * mk_scale aa ws)%Z in
     if is_total || ((0 <=? start) && (start + size <=? lena)) then
       ok (Build_array size (get_sub_data lena aa ws len (arr_data a) i))
     else Error ErrOob.

  Definition set_sub lena (aa:arr_access) ws len (a:array lena) i (b:array (arr_size ws len)) : exec (array lena) :=
    let size := arr_size ws len in
    let start := (i * mk_scale aa ws)%Z in
    if is_total || ((0 <=? start) && (start + size <=? lena)) then
      ok (Build_array lena (set_sub_data lena aa ws len (arr_data a) i (arr_data b)))
    else Error ErrOob.

  End MODE_SUB.

  (* The accesses depend on the mode through [is_total] only. *)
  Lemma get_is_totalE {sm1 sm2 : SemMode} len al aa ws (a : array len) i :
    is_total (sm := sm1) = is_total (sm := sm2) ->
    get (sm := sm1) al aa ws a i = get (sm := sm2) al aa ws a i.
  Proof. exact: read_is_totalE. Qed.

  Lemma set_is_totalE {sm1 sm2 : SemMode} len ws (a : array len) al aa i (v : word ws) :
    is_total (sm := sm1) = is_total (sm := sm2) ->
    set (sm := sm1) a al aa i v = set (sm := sm2) a al aa i v.
  Proof. exact: write_is_totalE. Qed.

  Lemma get_sub_is_totalE {sm1 sm2 : SemMode} lena aa ws len (a : array lena) i :
    is_total (sm := sm1) = is_total (sm := sm2) ->
    get_sub (sm := sm1) aa ws len a i = get_sub (sm := sm2) aa ws len a i.
  Proof. by rewrite /get_sub => ->. Qed.

  Lemma set_sub_is_totalE {sm1 sm2 : SemMode} lena aa ws len (a : array lena) i
      (b : array (arr_size ws len)) :
    is_total (sm := sm1) = is_total (sm := sm2) ->
    set_sub (sm := sm1) aa a i b = set_sub (sm := sm2) aa a i b.
  Proof. by rewrite /set_sub => ->. Qed.

  Definition of_list {ws} (l:list (word ws)) : array (Z.of_nat (size l) * wsize_size ws) :=
    let m := Mz.empty in
    let do8 (mz: Mz.t _ * Z) (w:u8) :=
      let '(m,z) := mz in
      (Mz.set m z w, Z.succ z) in
    let dow (mz: Mz.t _ * Z) (w:word ws) :=
      foldl do8 mz (LE.encode w) in
    let '(m, z) := foldl dow (Mz.empty u8, 0%Z) l in
    {| arr_data := m |}.

  Definition uincl {len1 len2} (a1 : array len1) (a2 : array len2) :=
    (len1 = len2)%Z /\
    ∀ i w, read a1 Aligned i U8 = ok w -> read a2 Aligned i U8 = ok w.

  Lemma uincl_refl len (a: array len) : uincl a a.
  Proof. done. Qed.

  Lemma uincl_trans {len1 len2 len3}
    (a2: array len2) (a1: array len1) (a3: array len3) :
    uincl a1 a2 -> uincl a2 a3 -> uincl a1 a3.
  Proof.
    move=> [l1 h1] [l2 h2]; split; first by lia.
    by move=> ?? /h1 /h2.
  Qed.

  Lemma uincl_len {len1 len2}  (a1: array len1) (a2: array len2) :
    uincl a1 a2 -> len1 = len2.
  Proof. by case. Qed.

  End WITH_POINTER_DATA.

  Definition is_uincl x y (a: array x) (b: array y) : bool :=
    (x == y) &&
    (all (fun i => match read a Aligned i U8, read b Aligned i U8 with Ok p, Ok q => p == q | Ok _, Error _ => false | Error _, _ => true end) (ziota 0 x)).

  Lemma is_uinclP x y (a: array x) (b: array y) :
    reflect (uincl a b) (is_uincl a b).
  Proof.
    rewrite /uincl /is_uincl.
    case: (x =P y); last by right; tauto.
    move => ?; subst; case: allP => h; [ left | right ].
    - split; first by [].
      move => i w; rewrite /read /= is_align8 add_0 /=; t_xrbindP => _ p ok_p <- <-.
      move: h => /(_ i); rewrite in_ziota => /(_ (get_valid8 ok_p)).
      rewrite /read /= is_align8 add_0 ok_p /=.
      by case: get8 => //= => ? /eqP <-.
    case => _ k; apply: h => i; rewrite in_ziota => i_bounds.
    move: k => /(_ i).
    rewrite /read /= is_align8 add_0 /=.
    case: get8; last by [].
    move => x /(_ _ erefl).
    case: get8; last by [].
    by move => /= ? /ok_inj <-.
  Qed.

  Lemma mk_scale_U8 aa : mk_scale aa U8 = 1%Z.
  Proof. by rewrite /mk_scale wsize8; case aa. Qed.

  Lemma get8_read len (m : array len) aa k :
    get Aligned aa U8 m k = read m Aligned k U8.
  Proof. by rewrite /get mk_scale_U8 Z.mul_1_r. Qed.

  Lemma set_get8 len (m m':array len) al aa i ws (v: word ws) :
    set m al aa i v = ok m' ->
    forall k,
      read m' Aligned k U8 =
        let j := (k - i * mk_scale aa ws)%Z in
         if ((0 <=? j) && (j <? wsize_size ws))%Z then ok (LE.wread8 v j)
         else read m Aligned k U8.
  Proof. by eauto using write_read8. Qed.

  Lemma setP len (m m':array len) al al' i1 i2 ws (v: word ws) :
    set m al AAscale i1 v = ok m' ->
    get al' AAscale ws m' i2 = if i1 == i2 then ok v else get al' AAscale ws m i2.
  Proof.
    rewrite /set /get; case:eqP => [<- | hne hw]; last first.
    - apply: (CoreMem.writeP_neq _ hw); move=> ??; rewrite !addE /mk_scale;nia.
    move => hwrite.
    apply: writeP_eq.
    have hal := is_align_scale i1 ws.
    move: hwrite; rewrite /write (is_aligned_if_is_align al hal) (is_aligned_if_is_align al' hal).
    exact.
  Qed.

  Lemma setP_eq len (m m':array len) al i1 ws (v: word ws) :
    set m al AAscale i1 v = ok m' ->
    get al AAscale ws m' i1 = ok v.
  Proof. by move=> /setP ->; rewrite eqxx. Qed.

  Lemma setP_neq len (m m':array len) al al' i1 i2 ws (v: word ws) :
    i1 != i2 ->
    set m al AAscale i1 v = ok m' ->
    get al' AAscale ws m' i2 = get al' AAscale ws m i2.
  Proof. by move=> /negPf h /setP ->; rewrite h. Qed.

  Lemma mk_scale_bound aa ws : (1 <= mk_scale aa ws <= wsize_size ws)%Z.
  Proof. rewrite /mk_scale; have := wsize_size_pos ws; case:aa; lia. Qed.

  Lemma get_bound ws len al aa (t:array len) i w :
    get al aa ws t i = ok w ->
    [/\ 0 <= i * mk_scale aa ws,
        i * mk_scale aa ws + wsize_size ws <= len &
        is_aligned_if al (i * mk_scale aa ws) ws]%Z.
  Proof.
    move=> hg; assert (h := read_validw hg); move: h.
    by rewrite validw_in_range => /andP [] ? /in_rangeP [].
  Qed.

  Lemma set_bound ws len al aa (a t:array len) i (w:word ws) :
    set a al aa i w = ok t ->
    [/\ 0 <= i * mk_scale aa ws,
        i * mk_scale aa ws +  wsize_size ws <= len &
        is_aligned_if al (i * mk_scale aa ws) ws]%Z.
  Proof.
    move=> hs; have : validw a al (i * mk_scale aa ws) ws by apply /(writeV w); exists t.
    by rewrite validw_in_range => /andP [] ? /in_rangeP [].
  Qed.

  Lemma get_empty (n:Z) off :
    read (empty n) Aligned off U8 = if (0 <=? off) && (off <? n) then Error ErrAddrUndef else Error ErrOob.
  Proof.
    by rewrite -get_read8 /memory_model.get /= /get8 /in_bound /is_init /=; case: ifP.
  Qed.

  Lemma get0 (n:Z) off : (0 <= off ∧ off < n)%Z ->
    read (empty n) Aligned off U8 = Error ErrAddrUndef.
  Proof. by rewrite get_empty => -[/ZleP -> /ZltP ->]. Qed.

  Lemma uincl_empty len len' (t:array len') :
    len = len' -> uincl (empty len) t.
  Proof.
    move=> ?; subst len'; split => //.
    by move=> i w; rewrite get_empty; case: ifP.
  Qed.

  Lemma uincl_validw {len1 len2} (a1 : array len1) (a2 : array len2) al ws i :
    uincl a1 a2 -> validw a1 al i ws -> validw a2 al i ws.
  Proof.
    move=> [h1 _]; rewrite !validw_in_range => /andP [] -> /= /in_rangeP ?; apply /in_rangeP; lia.
  Qed.

  Lemma uincl_get {len1 len2} (a1 : array len1) (a2 : array len2) al aa ws i w :
    uincl a1 a2 ->
    get al aa ws a1 i = ok w ->
    get al aa ws a2 i = ok w.
  Proof.
    rewrite /get => -[_ hu] hr; have {hr}[ha hr] := read_read8 hr.
    rewrite (read8_read al (v:=w)) ?ha // => al' k /hr.
    rewrite (read8_alignment Aligned) => /hu.
    by rewrite (read8_alignment al').
  Qed.

  Lemma uincl_set {ws len1 len2} (a1 a1': array len1) (a2: array len2) al aa i (w:word ws) :
    uincl a1 a2 ->
    set a1 al aa i w = ok a1' ->
    exists a2', set a2 al aa i w = ok a2' /\ uincl a1' a2'.
  Proof.
    rewrite /set; set k := _ * _ => hu hw1.
    have /(writeV w) [a2' hw2]: validw a2 al k ws by apply /(uincl_validw hu) /(writeV w); exists a1'.
    exists a2'; split => //.
    case: hu => hle hu; split => //.
    move=> j wj; rewrite (write_read8 hw1) (write_read8 hw2) /=.
    by case:ifP => // _; apply: hu.
  Qed.

  Lemma fcopy_uincl ws len (a t1 t2 a1 : array len) i j:
    uincl t1 t2 ->
    fcopy ws a t1 i j = ok a1 ->
    exists2 a2, fcopy ws a t2 i j = ok a2 & uincl a1 a2.
  Proof.
    rewrite /fcopy; elim: (ziota i j) t1 t2 => {i j} [ | i il hrec] t1 t2 hu /=.
    + by move=> [<-]; exists t2.
    t_xrbindP => t1' w -> hset hfold /=.
    by have [t2' [-> /hrec ]] /= := uincl_set hu hset; apply.
  Qed.

  Lemma uincl_copy ws n a1 a2 a1' :
     uincl a1 a2 ->
     @copy partial ws n a1 = ok a1' ->
     @copy partial ws n a2 = ok a1'.
  Proof.
    move=> hu; rewrite /copy /fcopy.
    elim: ziota (empty _) => [ | i il hrec] a //=.
    t_xrbindP => a' w /(uincl_get hu) -> /= ->; apply: hrec.
  Qed.

  Lemma fill_aux_ok len bytes : size bytes ≤ Z.to_nat len → is_ok (fill_aux len bytes).
  Proof.
    move => hsize.
    have [hneg|hpos] := Z.nonpos_pos_cases len.
    + have: size bytes = 0%nat by lia.
      by move=> /size0nil ->.
    have : (0, empty len).1 + Z.of_nat (size bytes) <= len by rewrite /=; lia.
    clear hsize.
    have : bytes = [::] ∨ in_bound (0, empty len).2 (0, empty len).1 by right; apply /ZltP.
    rewrite /fill_aux; move: (0, empty len).
    elim: bytes => // b bytes ih [] i t /= [ // | ] hpt.
    rewrite {2}/set -set_write8 /= /set8 Z.mul_1_r hpt /= => hsize.
    case/in_boundP: hpt => le0p lept.
    apply: ih; last by rewrite /=; lia.
    case: bytes hsize; first by left.
    move => x bytes /= hsize; right.
    apply/in_boundP; lia.
  Qed.

  Definition fill_size len l a :
    fill len l = ok a ->
    Z.to_nat len = size l.
  Proof. by rewrite /fill; t_xrbindP => /eqP. Qed.

  Lemma fill_get8 len l a :
    fill len l = ok a ->
    forall k,
      read a Aligned k U8 =
        if (0 <=? k) && (k <? len) then ok (nth 0%R l (Z.to_nat k))
        else Error ErrOob.
  Proof.
    rewrite /fill /fill_aux; t_xrbindP=> /eqP hsize -[z {}a] /= hfold <- k.
    have [hneg|hpos] := Z.nonpos_nonneg_cases len.
    + move: hfold.
      have: size l = 0%nat by lia.
      move=> /size0nil -> /= [_ <-].
      rewrite get_empty.
      by case: andP => //; rewrite !zify; lia.
    have: forall z0 a0,
      foldM (fun w it => Let t := set it.2 Aligned AAscale it.1 w in ok (it.1 + 1, t)) (z0, a0) l = ok (z, a) ->
      read a Aligned k U8 =
        let i := k - z0 in
        if (0 <=? i) && (i <? Z.of_nat (size l)) then ok (nth 0%R l (Z.to_nat i))
        else read a0 Aligned k U8;
      last first.
    + move=> /(_ _ _ hfold) ->.
      rewrite Z.sub_0_r get_empty /=.
      rewrite hsize Z2Nat.id //.
      by case: andb.
    elim: l {hsize hfold} => [ | w l ih] z0 a0 /=.
    + move=> [_ <-].
      by case: ifP => //; rewrite !zify; lia.
    t_xrbindP=> _ a1 hset <- /ih -> /=.
    have ->:
      (0 <=? k - z0) && (k - z0 <? Pos.of_succ_nat (size l)) =
      (k == z0) || (0 <=? k - (z0 + 1)) && (k - (z0 + 1) <? Z.of_nat (size l)).
    + by apply /idP/idP; rewrite !zify (rwR2 (@eqP _)); lia.
    have := setP Aligned k hset; rewrite !get8_read => ->.
    rewrite orbC.
    case: ifP => /=.
    + rewrite !zify => h.
      by have ->: Z.to_nat (k - z0) = S (Z.to_nat (k - (z0+1))) by lia.
    move=> _.
    rewrite eq_sym.
    case: eqP => [<- | //].
    by rewrite Z.sub_diag.
  Qed.

  Lemma set_sub_data_get8 lena aa ws a len i t k:
    Mz.get (@set_sub_data lena aa ws len a i t) k =
      let j := (k - i * mk_scale aa ws)%Z in
      if [&& 0 <=? j, j <? arr_size ws len, 0 <=? k & k <? lena] then Mz.get t j
      else Mz.get a k.
  Proof.
    rewrite /set_sub_data.
    elim /natlike_ind_full: (arr_size ws len) a => [ {}len hneg | {}len hpos ih ] data.
    + rewrite ziota_neg //=.
      by case: ifPn => //; rewrite !zify; lia.
    rewrite ziotaS_cat // foldr_cat Z.add_0_l /= ih.
    case: ifPn; rewrite !zify => h3.
    + by case: ifPn; rewrite !zify => // h5; nia.
    case: ifPn; rewrite !zify => h4; case: ifPn; rewrite !zify => h5; last done; last nia.
    + have -> : k = i * mk_scale aa ws + len by nia.
      have -> : i * mk_scale aa ws + len - i * mk_scale aa ws = len by ring.
      by case: (Mz.get t len) => [w|]; rewrite ?Mz.setP ?Mz.removeP; case: eqP => // -[].
    by case: (Mz.get t len) => [w|]; rewrite ?Mz.setP ?Mz.removeP; case: eqP => // ?; nia.
  Qed.

  Lemma set_sub_get8 aa ws lena a len i t a' :
    @set_sub partial lena aa ws len a i t = ok a' ->
    forall k,
      read a' Aligned k U8 =
        let j := (k - i * mk_scale aa ws)%Z in
        if (0 <=? j) && (j <? arr_size ws len) then read t Aligned j U8
        else read a Aligned k U8.
  Proof.
    rewrite /set_sub or_is_total_partial; case: andP => // -[/ZleP h1 /ZleP h2] [<-] /= k.
    rewrite -!get_read8 /memory_model.get /= /get8 /is_init /in_bound set_sub_data_get8 /=.
    case: (boolP [&& _, _, _ & _]); rewrite /= !zify => h3.
    all: case: andP; rewrite !zify //= => ?; case: andP; rewrite !zify //= => ?; lia.
  Qed.

  Lemma set_sub_bound aa ws lena a len i t a' :
    @set_sub partial lena aa ws len a i t = ok a' ->
    0 <= i * mk_scale aa ws /\ i * mk_scale aa ws + arr_size ws len <= lena.
  Proof. by rewrite /set_sub or_is_total_partial; case: ifP => //; rewrite !zify. Qed.

  Transparent arr_size. Opaque Z.mul ziota.
  Lemma set_sub_get lena ws len (t: array lena) i (s: array (arr_size ws len)) t' al :
    set_sub AAscale t i s = ok t' ->
    forall j,
    get al AAscale ws t' j =
      if ((i <=? j) && (j <? i + len))%Z then get al AAscale ws s (j - i)%Z
      else get al AAscale ws t j.
  Proof.
    move=> hget j.
    have ht':= set_sub_get8 hget.
    rewrite /get !readE !is_aligned_if_is_align ?is_align_scale // /=.
    case: ifPn.
    + move=> /andP[]/ZleP ? /ZltP ?.
      have -> // :
        mapM (λ k : Z, read t' al (add ( j      * wsize_size ws)%Z k) U8) (ziota 0 (wsize_size ws)) =
        mapM (λ k : Z, read s  al (add ((j - i) * wsize_size ws)%Z k) U8) (ziota 0 (wsize_size ws)).
      apply eq_mapM => k; rewrite in_ziota => /andP []/ZleP ? /ZltP ?.
      rewrite !(read8_alignment Aligned _ al).
      rewrite ht' /= !WArray.addE.
      case: ifPn => [ _ | /negP]; first by f_equal; ring.
      elim; apply/andP; split; [apply/ZleP|apply/ZltP; rewrite /arr_size]; nia.
    move=> /negP hij.
    have -> // :
        mapM (λ k : Z, read t' al (add (j * wsize_size ws)%Z k) U8) (ziota 0 (wsize_size ws)) =
        mapM (λ k : Z, read t  al (add (j * wsize_size ws)%Z k) U8) (ziota 0 (wsize_size ws)).
    apply eq_mapM => k; rewrite in_ziota => /andP []/ZleP ? /ZltP ?.
    rewrite !(read8_alignment Aligned _ al).
    rewrite ht' /= !WArray.addE /arr_size.
    case: ifPn => // /andP [] /ZleP ? /ZltP ?; elim hij.
    apply/andP; split; [apply/ZleP|apply/ZltP]; nia.
  Qed.
  Transparent Z.mul ziota. Opaque arr_size.

  Lemma get_sub_data_get8 lena aa ws a len i k:
    Mz.get (get_sub_data lena aa ws len a i) k =
      let start := (i * mk_scale aa ws)%Z in
      if (0 <=? k) && (k <? arr_size ws len) then get_in_bounds lena a (start + k)
      else None.
  Proof.
    rewrite /get_sub_data -(Mz.get0 u8 k).
    elim /natlike_ind_full: (arr_size ws len) (Mz.empty u8) => [ {}len hneg | {}len hpos ih ] b.
    + rewrite ziota_neg //=.
      by case: ifPn => //; rewrite !zify; lia.
    rewrite ziotaS_cat // foldr_cat Z.add_0_l /= ih.
    case: ifPn; rewrite !zify => h3; case: ifPn; rewrite !zify => h4 //.
    + nia.
    + case heq: (get_in_bounds lena a) => [w|].
      + by rewrite Mz.setP; case: eqP => [<- | ]; [rewrite heq | nia].
      by rewrite Mz.removeP; case: eqP => [<- | ]; [rewrite heq | nia].
    case heq: (get_in_bounds lena a) => [w|].
    + by rewrite Mz.setP; case: eqP => //; nia.
    by rewrite Mz.removeP; case: eqP => //; nia.
  Qed.

  Lemma get_sub_get8 aa ws lena a len i a' :
    @get_sub partial lena aa ws len a i = ok a' ->
    forall k,
      read a' Aligned k U8 =
        let start := (i * mk_scale aa ws)%Z in
        if (0 <=? k) && (k <? arr_size ws len) then read a Aligned (start + k) U8
        else Error ErrOob.
  Proof.
    rewrite /get_sub or_is_total_partial; case: andP => // -[/ZleP h1 /ZleP h2] [<-] /= k.
    rewrite -!get_read8 /memory_model.get /= /get8 /is_init /in_bound get_sub_data_get8 /get_in_bounds /=.
    case: (boolP ((0 <=? k) && (k <? arr_size ws len))) => //= hk.
    have -> // : (0 <=? i * mk_scale aa ws + k) && (i * mk_scale aa ws + k <? lena).
    by move: hk; rewrite !zify; lia.
  Qed.

  Lemma get_sub_bound aa ws lena a len i a' :
    @get_sub partial lena aa ws len a i = ok a' ->
    0 <= i * mk_scale aa ws /\ i * mk_scale aa ws + arr_size ws len <= lena.
  Proof. by rewrite /get_sub or_is_total_partial; case: ifP => //; rewrite !zify. Qed.

  Lemma uincl_get_sub {len1 len2} (a1 : array len1) (a2 : array len2)
      aa ws len i t1 :
    uincl a1 a2 ->
    get_sub aa ws len a1 i = ok t1 ->
    exists2 t2, get_sub aa ws len a2 i = ok t2 & uincl t1 t2.
  Proof.
    move=> [hlen hu] hget.
    have := get_sub_get8 hget.
    have := @get_sub_get8 aa ws len2 a2 len i _.
    move: hget; rewrite /get_sub or_is_total_partial; case: andP => // -[/ZleP h1 /ZleP h2] [_].
    case: andP; rewrite !zify => h3; last by lia.
    move=> /(_ _ refl_equal) hr2 hr1; eexists => //; split; first by lia.
    by move=> k w; rewrite hr1 hr2; case: ifP => // ? /hu.
  Qed.

  Lemma uincl_set_sub {ws len1 len2 len} (a1 a1': array len1) (a2: array len2) aa i
        (t1 t2:array (arr_size ws len)) :
    uincl a1 a2 -> uincl t1 t2 ->
    set_sub aa a1 i t1 = ok a1' ->
    exists2 a2', set_sub aa a2 i t2 = ok a2' & uincl a1' a2'.
  Proof.
    move=> [hlen1 hget1] [hlen2 hget2] hset.
    have := set_sub_get8 hset.
    have := @set_sub_get8 aa ws len2 a2 len i _.
    move: hset; rewrite /set_sub or_is_total_partial; case: andP => // -[/ZleP h1 /ZleP h2] [_].
    case: andP; rewrite !zify => h3; last by lia.
    move=> /(_ _ _ refl_equal) hr2 hr1; eexists => //; split; first by lia.
    by move=> k w; rewrite hr1 hr2; case: ifP => // [ ? /hget2| ? /hget1].
  Qed.

  Transparent arr_size.
  Lemma get_sub_get ws lena len (t:WArray.array lena) i st al :
    WArray.get_sub AAscale ws len t i = ok st ->
    forall j, (0 <= j < len)%Z ->
    WArray.get al AAscale ws st j = WArray.get al AAscale ws t (i + j)%Z.
  Proof.
    move=> /WArray.get_sub_get8 => hr j hj.
    rewrite /WArray.get !readE !is_aligned_if_is_align ?WArray.is_align_scale //.
    have -> // :
      mapM (λ k : Z, read st al (add (j * mk_scale AAscale ws)%Z k) U8) (ziota 0 (wsize_size ws)) =
      mapM (λ k : Z, read t al (add ((i + j) * mk_scale AAscale ws)%Z k) U8) (ziota 0 (wsize_size ws)).
    apply eq_mapM => k; rewrite in_ziota => /andP []/ZleP ? /ZltP ?.
    rewrite !(read8_alignment Aligned _ al).
    rewrite hr /= !WArray.addE.
    have ? := wsize_size_pos ws.
    have -> /= : (0 <=? j * wsize_size ws + k)%Z.
    + by apply/ZleP; lia.
    have -> /= : (j * wsize_size ws + k <? arr_size ws len)%Z.
    + by apply /ZltP; rewrite /arr_size; nia.
    f_equal; ring.
  Qed.
  Opaque arr_size.
End WArray.

#[global]
Hint Resolve WArray.uincl_refl : core.

(* -------------------------------------------------------------------- *)
(* ** The arrays written in the total mode                                *)

Local Opaque ziota.

(* The writes of bytes of the total mode. *)
Lemma foldM_set8_total len (t t' : WArray.array len) (f : Z -> u8) (ptr : Z) l :
  foldM (fun k m => memory_model.set (sm := total) m (add ptr k) (f k)) t l = ok t' ->
  forall j, Mz.get t'.(WArray.arr_data) j =
    if (j - ptr \in l) && WArray.in_bound t j then Some (f (j - ptr))
    else Mz.get t.(WArray.arr_data) j.
Proof.
elim: l t => [ | k l ih] t /=.
- by move=> [<-] j.
move=> /ih{}ih j; rewrite ih /= in_cons WArray.addE /WArray.in_bound /=.
have hjk : (j - ptr == k) = (ptr + k == j) by apply/eqP/eqP; lia.
rewrite hjk; case hkb: ((0 <=? ptr + k) && (ptr + k <? len)) => /=.
- rewrite Mz.setP; case: eqP => [<- | _] /=; last by case: ifP.
  by rewrite hkb; case: ifP => //; have -> : ptr + k - ptr = k by ring.
case: (ptr + k =P j) => [<- | _] //=.
by rewrite hkb !andbF.
Qed.

Lemma set_total_data len ws (t t' : WArray.array len) al aa i (w : word ws) :
  WArray.set (sm := total) t al aa i w = ok t' ->
  forall j, Mz.get t'.(WArray.arr_data) j =
    let k := j - i * mk_scale aa ws in
    if [&& 0 <=? k, k <? wsize_size ws & WArray.in_bound t j] then Some (LE.wread8 w k)
    else Mz.get t.(WArray.arr_data) j.
Proof.
rewrite /WArray.set /CoreMem.write /= => /foldM_set8_total h j.
rewrite h in_ziota /=.
by rewrite -andbA.
Qed.

Lemma set_total_is_init len ws (t t' : WArray.array len) al aa i (w : word ws) j :
  WArray.set (sm := total) t al aa i w = ok t' ->
  WArray.is_init t' j =
    [&& 0 <=? j - i * mk_scale aa ws, j - i * mk_scale aa ws <? wsize_size ws & WArray.in_bound t j]
    || WArray.is_init t j.
Proof. by move=> h; rewrite /WArray.is_init (set_total_data h) /=; case: ifP. Qed.

Lemma fill_data len l (a : WArray.array len) :
  WArray.fill len l = ok a ->
  forall k, Mz.get a.(WArray.arr_data) k =
    if (0 <=? k) && (k <? len) then Some (nth 0%R l (Z.to_nat k)) else None.
Proof.
rewrite /WArray.fill /WArray.fill_aux; t_xrbindP => /eqP hsize -[z a'] /= hfold <- k.
have : forall z0 (a0 : WArray.array len),
  foldM (fun w it => Let t := WArray.set it.2 Aligned AAscale it.1 w in ok (it.1 + 1, t)) (z0, a0) l = ok (z, a') ->
  forall k, Mz.get a'.(WArray.arr_data) k =
    if [&& 0 <=? k - z0, k - z0 <? Z.of_nat (size l) & WArray.in_bound a0 k]
    then Some (nth 0%R l (Z.to_nat (k - z0))) else Mz.get a0.(WArray.arr_data) k.
- elim: (l) => [ | w l' ih] z0 a0 /=.
  + move=> [_ <-] k'; case: ZleP => //= ?; case: ZltP => //= ?; lia.
  t_xrbindP => _ a1 hset <- /ih{}ih k'.
  rewrite ih (set_total_data (write_totalE hset)) /= Z.mul_1_r.
  rewrite /WArray.in_bound /= wsize8.
  have [h | [<- | h]] := Z.lt_trichotomy k' z0.
  + have -> : (0 <=? k' - (z0 + 1)) = false by apply/ZleP; lia.
    have -> : (0 <=? k' - z0) = false by apply/ZleP; lia.
    done.
  + rewrite Z.sub_diag /=.
    have -> : (0 <=? k' - (k' + 1)) = false by apply/ZleP; lia.
    by rewrite /LE.wread8 LE.encode8E.
  have -> : (0 <=? k' - (z0 + 1)) = true by apply/ZleP; lia.
  have -> : (0 <=? k' - z0) = true by apply/ZleP; lia.
  have -> : (k' - z0 <? 1) = false by apply/ZltP; lia.
  have -> : (k' - (z0 + 1) <? Z.of_nat (size l')) = (k' - z0 <? Pos.of_succ_nat (size l')) by apply/ZltP/ZltP; lia.
  case: ifP => //= _.
  have -> : Z.to_nat (k' - z0) = S (Z.to_nat (k' - (z0 + 1))) by lia.
  done.
move=> /(_ _ _ hfold k); rewrite Z.sub_0_r /= Mz.get0 => ->.
rewrite /WArray.in_bound hsize.
case: (ZleP 0 k) => //= ?; case: (ZltP k len) => ? /=.
- by rewrite andbT; case: ZltP => //; lia.
by rewrite andbF.
Qed.

(* [fill] succeeds on a list of the right size. *)
Lemma fill_size_ok len l :
  size l = Z.to_nat len -> exists a, WArray.fill len l = ok a.
Proof.
move=> hsize; rewrite /WArray.fill hsize eqxx /=.
have : is_ok (WArray.fill_aux len l) by apply: WArray.fill_aux_ok; rewrite hsize.
by case: WArray.fill_aux => // -[z a] _; exists a.
Qed.

(* In the array of the bytes [f k], the cell [k] is initialised to [0xFF]
   exactly when it is in bounds and [f k] is [0xFF]. *)
Lemma rdflt_fill_map_initb len (f : Z -> u8) k :
  WArray.is_initb (rdflt (WArray.empty len) (WArray.fill len (map f (ziota 0 len)))) k =
  [&& 0 <=? k, k <? len & f k == wrepr U8 (-1)].
Proof.
have [|a ha] := @fill_size_ok len (map f (ziota 0 len)).
- by rewrite size_map size_ziota.
rewrite ha /= /WArray.is_initb (fill_data ha).
case: ZleP => //= ?; case: ZltP => //= ?.
rewrite (nth_map 0) ?nth_ziota ?size_ziota.
- by rewrite Z.add_0_l Z2Nat.id.
all: by apply/ssrnat.ltP; lia.
Qed.

(* [fill] succeeds on a list of the right size, and initialises every cell. *)
Lemma rdflt_fill_is_init len l i :
  size l = Z.to_nat len -> 0 <= i < len ->
  WArray.is_init (rdflt (WArray.empty len) (WArray.fill len l)) i.
Proof.
move=> /fill_size_ok [a ha] hi.
rewrite ha /=.
rewrite /WArray.is_init (fill_data ha).
have -> // : (0 <=? i) && (i <? len) = true by apply/andP; split; [apply/ZleP | apply/ZltP]; lia.
Qed.
