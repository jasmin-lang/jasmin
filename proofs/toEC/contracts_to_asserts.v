(* ** Imports and settings *)
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq eqtype.
From Coq Require Import Uint63.
Require Import expr compiler_util normalize_calls safety_common.

Local Open Scope seq_scope.

(* ** The contracts of the functions as assertions and assumptions

   The semantics evaluates the precondition of a function at each call, in a
   state where only the parameters of the contract are bound, to the
   arguments of the call; and its postcondition on return, in a state where the
   parameters of the contract are bound to the arguments of the call and its
   results to the results of the function. The pass makes these checks
   assertions and assumptions of the program, in two places.

   In the body of a function with a contract, where [rpost] are the variables
   that the postcondition reads:

     iparams := params (those in rpost);  assume pre[iparams := params];
     body;  ires := res (those in rpost, of another type);
     assert post[ires := res (the others)]

   At the entry, the parameters hold the arguments of the call, truncated to
   the types of the parameters, as the contract sees them: the precondition
   reads them under the renaming. The parameters of the contract that the
   postcondition reads are copied, since the body may change the parameters;
   the variables of the contract are not variables of the function
   ([check_contract]), so the body leaves the copies unchanged. At the exit,
   a result of the type of the result of the function holds the value that
   the call returns, which the postcondition reads under the renaming; a
   result of another type (an array of the same size) is copied, truncated to
   that type, when the postcondition reads it.

   Around a call [xs = f(es)] to a function [f] with a contract, in the caller:

     ip := es (some of them);  assert pre[iparams := ys];  xs = f(ys);
     assume post[iparams := ys, ires := xs]

   An argument [e_k] is passed as it is, [y_k = x], when it is a local variable
   [x] of the type of the parameter, unless the postcondition reads the
   parameter and the call writes [x] ([call_arg]); otherwise it is copied into
   a fresh variable [y_k = ip_k]. The call takes the [ys] as arguments, which
   hold the values of [es] truncated to the types of the parameters, as the
   callee receives them, and those that the postcondition reads still hold
   them after the call. The results are not copied: the destinations of the
   call are pairwise distinct variables of the types of the results, as
   [normalize_calls] produces them, so after the call each of them holds its
   result; a destination [_] becomes a fresh variable. The variables of the
   contract are renamed in its assertions, which read no other local
   variable.

   The callers prove the precondition and the callee uses it; the callee
   proves the postcondition and the callers use it. Each condition is thus
   checked once and assumed once, on the same values as the semantics of the
   contracts: a program whose contracts are not evaluated, but whose
   assertions are, behaves as the source whose contracts are. The assumptions
   carry the label [contracts_lbl]; the source uses no label of the
   assumptions, neither in its code nor in the preconditions of its
   contracts. The contracts are kept: the extraction prints them as the
   specifications of the functions. *)

Module Import E.

  Definition pass : string := "contracts to asserts".

  Definition contract_error :=
    pp_internal_error_s pass
      "a contract does not match the signature of its function, reads a variable it does not bind, or binds a variable of the function, or binds a parameter or a result twice, or the parameters of the function are not distinct variables of the types of its arguments".

  Definition fresh_error (ii : instr_info) :=
    pp_internal_error_s_at pass ii "fresh auxiliary variable is not fresh".

  Definition call_error (ii : instr_info) :=
    pp_internal_error_s_at pass ii
      "the arguments or the destinations of a call to a function with a contract do not match its signature".

  Definition unknown_fun_error (ii : instr_info) :=
    pp_internal_error_s_at pass ii "call to an unknown function".

  Definition assume_label_error :=
    pp_internal_error_s pass
      "an assertion of the source uses a label reserved for the assumptions".

End E.

(* Renaming of the local variables of an expression. *)
Section RENAME_E.

Context (r : Mvar.t var).

Definition rename_var (x : var_i) : var_i :=
  if Mvar.get r x is Some y then {| v_var := y; v_info := v_info x |} else x.

Definition rename_gvar (x : gvar) : gvar :=
  if is_lvar x then mk_lvar (rename_var (gv x)) else x.

Fixpoint rename_e (e : pexpr) : pexpr :=
  match e with
  | Pconst _ | Pbool _ | Parr_init _ _ => e
  | Pvar x => Pvar (rename_gvar x)
  | Pget al aa ws x e => Pget al aa ws (rename_gvar x) (rename_e e)
  | Psub aa ws len x e => Psub aa ws len (rename_gvar x) (rename_e e)
  | Pload al ws e => Pload al ws (rename_e e)
  | Papp1 o e => Papp1 o (rename_e e)
  | Papp2 o e1 e2 => Papp2 o (rename_e e1) (rename_e e2)
  | PappN o es => PappN o (map rename_e es)
  | Pif t e e1 e2 => Pif t (rename_e e) (rename_e e1) (rename_e e2)
  end.

End RENAME_E.

(* Renaming of the local variables of an assertion. *)
Section RENAME.

Context (r : Mvar.t var).

Fixpoint rename_eassert (a : eassert) : eassert :=
  match a with
  | Pexpr e => Pexpr (rename_e r e)
  | PappN_safety o es => PappN_safety o (map (rename_e r) es)
  | Pis_var_init x => Pis_var_init (rename_var r x)
  | Pis_mem_init e1 e2 => Pis_mem_init (rename_e r e1) (rename_e r e2)
  | Pand a1 a2 => Pand (rename_eassert a1) (rename_eassert a2)
  end.

Definition rename_assertion (a : assertion) : assertion := (a.1, rename_eassert a.2).

End RENAME.

(* [xs_k] renamed into [ys_k]; when [xs] binds a variable twice, the last
   binding wins, as in [write_vars]. *)
Definition rename_map (xs ys : seq var_i) : Mvar.t var :=
  foldl (fun m xy => Mvar.set m (v_var xy.1) (v_var xy.2)) (Mvar.empty var) (zip xs ys).

Section ASM_OP.

Context `{asmop : asmOp}.
Context (fresh_var_ident : v_kind -> instr_info -> int -> string -> atype -> Ident.ident).

(* [xs_k := es_k], at the type [tys_k], for the [xs_k] in [R]. *)
Definition copy_es ii (R : Sv.t) (xs : seq var_i) (tys : seq atype) (es : pexprs) : cmd :=
  [seq MkI ii (Cassgn (Lvar xte.1) AT_none xte.2.1 xte.2.2)
     | xte <- zip xs (zip tys es) & Sv.mem (v_var xte.1) R].

Definition assert_all ii (asrts : assertions) : cmd :=
  map (fun a => MkI ii (Cassert a)) asrts.

(* The assertion that checks a postcondition, whatever the label of the
   contract. *)
Definition ensures_assertion (a : assertion) : assertion := (ensures_lbl, a.2).

(* The assumption of a condition of a contract. *)
Definition assume_assertion (a : assertion) : assertion := (contracts_lbl, a.2).

(* A fresh variable of the type of [x], named after it. The tally is the number
   of auxiliary variables already generated in the function: two copies of the
   same instruction receive distinct names from the memoising oracle. *)
Definition cvar_rank (acc : Sv.t) : int :=
  Sv.fold (fun _ k => Uint63.succ k) acc 0%uint63.

Definition fresh_cvar ii (X acc : Sv.t) (x : var_i) : cexec (Sv.t * var_i) :=
  let ty := vtype x in
  let y :=
    {| vtype := ty;
       vname := fresh_var_ident (Reg (Normal, Direct)) ii (cvar_rank acc)
                  (Ident.id_name (vname x)) ty;
    |}
  in
  Let _ := assert (~~ Sv.mem y (Sv.union X acc)) (E.fresh_error ii) in
  ok (Sv.add y acc, {| v_var := y; v_info := var_info_of_ii ii |}).

(* The variable that holds each result after the call: the destination, a
   variable of the type of the result, or a fresh variable for [_]. *)
Fixpoint call_dests ii (X acc : Sv.t) (lvs : lvals) (ires : seq var_i) :
  cexec (Sv.t * seq var_i) :=
  match lvs, ires with
  | [::], [::] => ok (acc, [::])
  | lv :: lvs, y :: ires =>
    Let r :=
      match lv with
      | Lvar x =>
        Let _ := assert (vtype x == vtype y) (E.call_error ii) in
        ok (acc, x)
      | Lnone _ ty =>
        Let _ := assert (ty == vtype y) (E.call_error ii) in
        fresh_cvar ii X acc y
      | _ => Error (E.call_error ii)
      end
    in
    Let rs := call_dests ii X r.1 lvs ires in
    ok (rs.1, r.2 :: rs.2)
  | _, _ => Error (E.call_error ii)
  end.

(* The variable that passes the argument [e] of type [ty] to the parameter
   [y] of the contract without a copy: [e] is a local variable [x] of type [ty],
   and the postcondition does not read [y] ([R]) or the call does not write [x]
   ([W]). *)
Definition call_arg (R W : Sv.t) (y : var_i) (ty : atype) (e : pexpr) : option var_i :=
  if e is Pvar x then
    if [&& is_lvar x, vtype (gv x) == ty & ~~ Sv.mem y R || ~~ Sv.mem (gv x) W] then Some (gv x)
    else None
  else None.

(* The variables [ys] that hold the arguments [es] for the parameters [xs], and
   the copies into the fresh ones. *)
Fixpoint call_args ii (X acc R W : Sv.t) (xs : seq var_i) (tys : seq atype) (es : pexprs) :
  cexec (Sv.t * (seq var_i * cmd)) :=
  match xs, tys, es with
  | [::], [::], [::] => ok (acc, ([::], [::]))
  | x :: xs, ty :: tys, e :: es =>
    Let r :=
      if call_arg R W x ty e is Some y then ok (acc, (y, [::]))
      else
        Let r := fresh_cvar ii X acc x in
        ok (r.1, (r.2, [:: MkI ii (Cassgn (Lvar r.2) AT_none ty e)]))
    in
    Let rs := call_args ii X r.1 R W xs tys es in
    ok (rs.1, (r.2.1 :: rs.2.1, r.2.2 ++ rs.2.2))
  | _, _, _ => Error (E.call_error ii)
  end.

Definition call_with_contract ii (X acc : Sv.t) (lvs : lvals) (f : funname)
  (es : pexprs) (tyin : seq atype) (ci : fun_contract) : cexec (Sv.t * cmd) :=
  let rpost := read_easserts [seq a.2 | a <- ci.(f_post)] in
  Let ra := call_args ii X acc rpost (vrvs lvs) ci.(f_iparams) tyin es in
  Let rd := call_dests ii X ra.1 lvs ci.(f_ires) in
  Let _ := assert (uniq [seq v_var x | x <- rd.2]) (E.call_error ii) in
  let ys := ra.2.1 in
  let mpre := rename_map ci.(f_iparams) ys in
  let mpost := rename_map (ci.(f_iparams) ++ ci.(f_ires)) (ys ++ rd.2) in
  ok (rd.1,
      ra.2.2
      ++ assert_all ii (map (rename_assertion mpre) ci.(f_pre))
      ++ MkI ii (Ccall [seq Lvar x | x <- rd.2] f [seq Plvar x | x <- ys])
      :: assert_all ii (map assume_assertion (map (rename_assertion mpost) ci.(f_post)))).

Context (p : _uprog).

Section CMD.

Context (c2a_i : Sv.t -> instr -> cexec (Sv.t * cmd)).

Fixpoint c2a_c (acc : Sv.t) (c : cmd) : cexec (Sv.t * cmd) :=
  match c with
  | [::] => ok (acc, [::])
  | i :: c =>
    Let ai := c2a_i acc i in
    Let ac := c2a_c ai.1 c in
    ok (ac.1, ai.2 ++ ac.2)
  end.

End CMD.

Fixpoint c2a_i (X acc : Sv.t) (i : instr) : cexec (Sv.t * cmd) :=
  let 'MkI ii ir := i in
  match ir with
  | Cassgn _ _ _ _ | Copn _ _ _ _ | Csyscall _ _ _ | Cassert _ => ok (acc, [:: i])
  | Ccall lvs f es =>
    if get_fundef (p_funcs p) f is Some fd then
      if fd.(f_contract) is Some ci then
        call_with_contract ii X acc lvs f es fd.(f_tyin) ci
      else ok (acc, [:: i])
    else Error (E.unknown_fun_error ii)
  | Cif e c1 c2 =>
    Let ac1 := c2a_c (c2a_i X) acc c1 in
    Let ac2 := c2a_c (c2a_i X) ac1.1 c2 in
    ok (ac2.1, [:: MkI ii (Cif e ac1.2 ac2.2)])
  | Cfor x r c =>
    Let ac := c2a_c (c2a_i X) acc c in
    ok (ac.1, [:: MkI ii (Cfor x r ac.2)])
  | Cwhile al c1 e info c2 =>
    Let ac1 := c2a_c (c2a_i X) acc c1 in
    Let ac2 := c2a_c (c2a_i X) ac1.1 c2 in
    ok (ac2.1, [:: MkI ii (Cwhile al ac1.2 e info ac2.2)])
  end.

Definition contract_vars (ci : fun_contract) : Sv.t :=
  Sv.union (vars_l ci.(f_iparams)) (vars_l ci.(f_ires)).

(* At the exit of a function, the results [ires] of the contract whose
   results [res] have another type than the type [tys] of the result, and the
   variables that hold the results for the postcondition: the result of the
   function when its type is that of the result, the result of the contract
   otherwise. *)
Definition res_cast (ires res : seq var_i) (tys : seq atype) : seq var_i :=
  [seq xrt.1 | xrt <- zip ires (zip res tys) & vtype (v_var xrt.2.1) != xrt.2.2].

Definition res_ren (ires res : seq var_i) (tys : seq atype) : seq var_i :=
  [seq if vtype (v_var xrt.2.1) == xrt.2.2 then xrt.2.1 else xrt.1 | xrt <- zip ires (zip res tys)].

(* The checks of the contract of the function, then its own assertions around
   the body whose calls check the contracts of their callees. *)
Definition contracts_to_asserts_fd (fd : ufundef) : cexec ufundef :=
  let X := Sv.union (vars_fd fd) (oapp contract_vars Sv.empty fd.(f_contract)) in
  Let ac := c2a_c (c2a_i X) Sv.empty fd.(f_body) in
  let body := ac.2 in
  if fd.(f_contract) is Some ci then
    let ii := if body is MkI ii _ :: _ then ii else dummy_instr_info in
    let rpost := read_easserts [seq a.2 | a <- ci.(f_post)] in
    let mpre := rename_map ci.(f_iparams) fd.(f_params) in
    let rcast := res_cast ci.(f_ires) fd.(f_res) fd.(f_tyout) in
    let mpost := rename_map ci.(f_ires) (res_ren ci.(f_ires) fd.(f_res) fd.(f_tyout)) in
    ok (with_body fd
          (copy_es ii rpost ci.(f_iparams) fd.(f_tyin) (map Plvar fd.(f_params))
           ++ assert_all ii (map assume_assertion (map (rename_assertion mpre) ci.(f_pre)))
           ++ body
           ++ copy_es ii (Sv.inter rpost (vars_l rcast)) ci.(f_ires) fd.(f_tyout)
                (map Plvar fd.(f_res))
           ++ assert_all ii (map ensures_assertion (map (rename_assertion mpost) ci.(f_post)))))
  else ok (with_body fd body).

(* The contract binds one variable per parameter and one per result, of its
   type, pairwise distinct among the parameters and among the results; its
   precondition reads only its parameters, its postcondition only its
   parameters and results; its variables are not variables of the function.
   The parameters of the function are pairwise distinct and of the types of
   its arguments: after the initialisation of the function, each of them holds
   its argument, as the parameter of the contract does. *)
Definition check_contract (fd : ufundef) : cexec unit :=
  if fd.(f_contract) is Some ci then
    let iparams := vars_l ci.(f_iparams) in
    assert
      [&& all2 (fun (x : var_i) ty => vtype x == ty) ci.(f_iparams) fd.(f_tyin),
          all2 (fun (x : var_i) ty => vtype x == ty) ci.(f_ires) fd.(f_tyout),
          all2 (fun (x : var_i) ty => vtype x == ty) fd.(f_params) fd.(f_tyin),
          uniq [seq v_var x | x <- fd.(f_params)],
          uniq [seq v_var x | x <- ci.(f_iparams)],
          uniq [seq v_var x | x <- ci.(f_ires)],
          size ci.(f_iparams) == size fd.(f_params),
          size ci.(f_ires) == size fd.(f_res),
          Sv.subset (read_easserts [seq a.2 | a <- ci.(f_pre)]) iparams,
          Sv.subset (read_easserts [seq a.2 | a <- ci.(f_post)]) (contract_vars ci)
        & disjoint (contract_vars ci) (vars_fd fd)]
      E.contract_error
  else ok tt.

(* The source uses no label of the assumptions: neither its code nor the
   preconditions of its contracts, which the callers check. *)
Definition no_assume_pre (fd : ufundef) : bool :=
  if fd.(f_contract) is Some ci then all (fun a => ~~ is_assume_label a.1) ci.(f_pre)
  else true.

Definition contracts_to_asserts_prog : cexec _uprog :=
  Let _ := assert (no_assume_prog (pT := progUnit) p
                   && all (fun f => no_assume_pre f.2) p.(p_funcs))
             E.assume_label_error in
  Let _ := allM (fun f => add_funname f.1 (add_finfo f.2.(f_info) (check_contract f.2)))
                p.(p_funcs) in
  Let funcs := map_cfprog contracts_to_asserts_fd (p_funcs p) in
  ok {| p_funcs := funcs; p_globs := p_globs p; p_extra := p_extra p |}.

End ASM_OP.
