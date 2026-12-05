open Utils
open Prog
module L = Location

let is_array_copy (x:lval) (e:expr) =
  match x with
  | Lvar x ->
    let x = L.unloc x in
    begin match x.v_ty with
    | Arr (xws, xn) ->
      begin match e with
      | Pvar y ->
        let y = L.unloc y.gv in
        begin match y.v_ty with
        | Arr(yws, yn) ->
           (* Ignore ill-typed copies: they are later rejected by “typing”. *)
           if arr_size yws yn < arr_size xws xn then None else
           if x.v_kind = Reg(Normal, Direct) then Some (xws, xn)
           else if y.v_kind = Reg(Normal, Direct) then Some (yws, arr_size xws xn / size_of_ws yws)
           else None
        | _ -> None
        end
      | _ -> None
      end
    | _ -> None
    end
  | _ -> None

(* Pretyping gives a dummy size or type to some operators, and the type of [_]
   comes from the signature of its operator. Both are fixed here, in the same
   way for all operators: the operator gets its size from the types of its
   arguments, then each [_] gets the type of the corresponding result. *)

let fix_lnone ty = function
  | Lnone (loc, _) -> Lnone (loc, ty)
  | x -> x

(* A wrong number of destinations is reported by the type checker. *)
let fix_lnones ctys xs =
  if List.compare_lengths ctys xs = 0 then
    List.map2 (fun cty x -> fix_lnone (Conv.ty_of_cty cty) x) ctys xs
  else xs

let copy_length loc ws e ty =
  let n = size_of ty in
  let wsn = size_of_ws ws in
  if n mod wsn <> 0 then
    Typing.error loc
      "the argument %a has size %i: it should be a multiple of %i"
      (Printer.pp_expr ~debug:false) e
      n wsn
  else Conv.cz_of_int (n / wsn)

(* [None] when the operator has nothing to fix. *)
let fix_sopn loc (o : 'asm Sopn.sopn) es tys : 'asm Sopn.sopn option =
  let open Pseudo_operator in
  let arg () = List.hd es, List.hd (Lazy.force tys) in
  match o with
  | Sopn.Opseudo_op (Ospill (k, _)) ->
    Some (Sopn.Opseudo_op (Ospill (k, List.map Conv.cty_of_ty (Lazy.force tys))))
  | Sopn.Opseudo_op (Ocopy (ws, _)) ->
    let e, ty = arg () in
    Some (Sopn.Opseudo_op (Ocopy (ws, copy_length loc ws e ty)))
  | Sopn.Opseudo_op (Oswap _) ->
    let _, ty = arg () in
    Some (Sopn.Opseudo_op (Oswap (Conv.cty_of_ty ty)))
  | Sopn.Opseudo_op (Odeclassify _) ->
    let _, ty = arg () in
    Some (Sopn.Opseudo_op (Odeclassify (Conv.cty_of_ty ty)))
  | Sopn.Oslh (SLHprotect_ptr _) ->
    let _, ty = arg () in
    let ws, len = array_kind ty in
    Some (Sopn.Oslh (SLHprotect_ptr (ws, Conv.cz_of_int len)))
  | Sopn.Opseudo_op (Onop | Odeclassify_mem _ | Omulu _ | Oaddcarry _ | Osubcarry _)
  | Sopn.Oslh (SLHinit | SLHupdate | SLHmove | SLHprotect _ | SLHprotect_ptr_fail _)
  | Sopn.Oasm _ -> None

let rec fix_length_eassert e =
  match e with
  | Pexpr _ -> e
  | PappN_safety (o, es) ->
    let e = List.hd es in
    let ty = Typing.type_of_expr e in
    let len = Conv.cz_of_int (size_of ty) in
    let o = match o with Ois_arr_init _ -> Operators.Ois_arr_init len | Ois_barr_init _ -> Ois_barr_init len in
    PappN_safety(o, es)
  | Pis_var_init _ | Pis_mem_init _ -> e
  | Pand(e1, e2) -> Pand (fix_length_eassert e1, fix_length_eassert e2)

let rec iac_stmt pd msfsz asmOp gd is = List.map (iac_instr pd msfsz asmOp gd) is
and iac_instr pd msfsz asmOp gd i =
  { i with i_desc = iac_instr_r pd msfsz asmOp gd i.i_loc i.i_desc }
and iac_instr_r pd msfsz asmOp gd loc ir =
  let iac_stmt = iac_stmt pd msfsz asmOp gd in
  let ty_args es = lazy (List.map (Typing.ty_expr pd gd loc) es) in
  match ir with
  | Cassgn (x, t, _, e) ->
    begin match is_array_copy x e with
      | None -> ir
      | Some (ws, n) ->
          warning IntroduceArrayCopy
            loc "an array copy is introduced";
          let op = Pseudo_operator.Ocopy(ws, Conv.cz_of_int n) in
          Copn([x], t, Sopn.Opseudo_op op, [e])
    end
  | Cif (b, th, el) -> Cif (b, iac_stmt th, iac_stmt el)
  | Cfor (i, r, s) -> Cfor (i, r, iac_stmt s)
  | Cwhile (a, c1, t, info, c2) -> Cwhile (a, iac_stmt c1, t, info, iac_stmt c2)
  | Copn (xs, t, o, es) ->
    begin match fix_sopn loc o es (ty_args es) with
    | None -> ir
    | Some o ->
      let xs = fix_lnones (Sopn.sopn_tout pd msfsz asmOp o) xs in
      Copn (xs, t, o, es)
    end

  | Csyscall(xs, o, es) ->
    begin match o with
    | Syscall_t.RandomBytes _ ->
      let ws, len = array_kind (List.hd (Lazy.force (ty_args es))) in
      let o = Syscall_t.RandomBytes (ws, Conv.cz_of_int len) in
      let xs = fix_lnones (Syscall.syscall_sig_u o).scs_tout xs in
      Csyscall(xs, o, es)
    end
  | Cassert (msg, e) ->
    Cassert (msg, fix_length_eassert e)

  | Ccall _ -> ir


let fix_length_contract fc =
  let doit = List.map (fun (msg, e) -> (msg, fix_length_eassert e)) in
  {fc with
    f_pre = doit fc.f_pre;
    f_post = doit fc.f_post }

let iac_func pd msfsz asmOp gd f =
  { f with f_body = iac_stmt pd msfsz asmOp gd f.f_body;
           f_contract = Option.map fix_length_contract f.f_contract}

let doit pd msfsz asmOp (p:(unit, 'asm) Prog.prog) : (unit, 'asm) Prog.prog =
  (fst p, List.map (iac_func pd msfsz asmOp (fst p)) (snd p))

