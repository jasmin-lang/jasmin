(* -------------------------------------------------------------------- *)
open Utils
open Prog
open Operators
open Mprog
open PrintCommon
module W = Wsize
module T = Type
module F = Format

(* -------------------------------------------------------------------- *)
let pp_print_X fmt z =
  Format.fprintf fmt "%s" (Z.format "#X" z)

(* -------------------------------------------------------------------- *)
let pp_gvar_i pp_var fmt v = pp_var fmt (L.unloc v)

(* -------------------------------------------------------------------- *)

let string_of_combine_flags = function
  | CF_LT s -> Format.sprintf "_%sLT" (string_of_signess s)
  | CF_LE s -> Format.sprintf "_%sLE" (string_of_signess s)
  | CF_EQ   -> Format.sprintf "_EQ"
  | CF_NEQ  -> Format.sprintf "_NEQ"
  | CF_GE s -> Format.sprintf "_%sGE" (string_of_signess s)
  | CF_GT s -> Format.sprintf "_%sGT" (string_of_signess s)

(* -------------------------------------------------------------------- *)
let as_string es =
  List.map (function
  | Papp1 (Oword_of_int U8, Pconst z) -> char_of_int (Z.to_int z)
  | _ -> raise Not_found
  ) es |> String.of_list

(* -------------------------------------------------------------------- *)

let pp_ge_aux ~debug (pp_len: 'len pp) (pp_var: 'len gvar pp) : associativity -> priority -> 'len gexpr pp =
  let pp_var_i = pp_gvar_i pp_var in
  let pp_gvar fmt (x: 'len ggvar) =
    let s = if is_gkvar x then "" else "/* global: */ " in
    Format.fprintf fmt "%s%a" s pp_var_i x.gv in

  let rec pp_expr side prio fmt = function
  | Pconst i    -> Z.pp_print fmt i
  | Pbool  b    -> F.fprintf fmt "%b" b
  | Parr_init _ -> assert false (* This case is handled in pp_gi *)
  | Pvar v      -> pp_gvar fmt v
  | Pget(al,aa,ws,x,e) ->
    let ws = non_default_wsize (L.unloc x.gv) ws in
    pp_arr_access pp_gvar (pp_expr NoAssoc priority_min) fmt al aa ws x e
  | Psub(aa,ws,len,x,e) ->
    let ws = non_default_wsize (L.unloc x.gv) ws in
    pp_arr_slice pp_gvar (pp_expr NoAssoc priority_min) pp_len fmt aa ws x e len
  | Pload(al,ws,e) ->
    pp_mem_access (pp_expr NoAssoc priority_min) fmt al (Some ws) e
  | Papp1(o, e) ->
     let p = priority_of_op1 o in
     optparent fmt prio side p "%s %a" (string_of_op1 ~debug o) (pp_expr Right p) e
  | Papp2(op,e1,e2) ->
    begin
     let p = priority_of_op2 op in
     match notation_of_op2 op with
     | OpNinfix ->
       optparent fmt prio side p "%a %s %a" (pp_expr Left p) e1 (string_of_op2 op) (pp_expr Right p) e2
     | OpNcall ->
       F.fprintf fmt "@[%s(%a,@ %a)@]" (string_of_op2 op) (pp_expr NoAssoc priority_min) e1 (pp_expr NoAssoc priority_min) e2
    end
  | PappN (Opack(_sz, pe), es) ->
    F.fprintf fmt "@[(%du%n)[%a]@]" (List.length es) (int_of_pe pe) (pp_list ",@ " (pp_expr NoAssoc priority_min)) es
  | PappN (Ocombine_flags c, es) ->
    F.fprintf fmt "@[%s(%a)@]" (string_of_combine_flags c) (pp_list ",@ " (pp_expr NoAssoc priority_min)) es
  | PappN (Oarray len, es) ->
     begin match as_string es with
     | s -> F.fprintf fmt "%S" s
     | exception Not_found ->
     F.fprintf fmt "/* %au8 */ @[{ %a }@]" Z.pp_print (Conv.z_of_cz len) (pp_list ",@ " (pp_expr NoAssoc priority_min)) es
     end
  | Pif(_, e,e1,e2) ->
     let p = priority_ternary in
     optparent fmt prio side p "%a ? %a : %a" (pp_expr Left p) e (pp_expr NoAssoc p) e1 (pp_expr Right p) e2
  in
  pp_expr

let pp_ge ~debug (pp_len: 'len pp) (pp_var: 'len gvar pp) : 'len gexpr pp =
   pp_ge_aux ~debug pp_len pp_var NoAssoc priority_min

let pp_ga ~debug (pp_len: 'len pp) (pp_var: 'len gvar pp) : 'len gassert pp =
  let pp_expr = pp_ge_aux ~debug pp_len pp_var in
  let pp_expr0 = pp_expr NoAssoc priority_min in
  let rec aux side prio fmt = function
   | Pexpr e -> F.fprintf fmt "%a" (pp_expr side prio) e
   | PappN_safety (o, es) ->
       let s =
         match o with
         | Ois_arr_init _len -> "is_arr_init"
         | Ois_barr_init _len -> "is_barr_init"
       in
       F.fprintf fmt "@[%s(%a)@]" s (pp_list ",@ " pp_expr0) es
   | Pis_var_init x -> F.fprintf fmt "@[is_var_init(%a)@]" (pp_gvar_i pp_var) x
   | Pis_mem_init (e1,e2) -> F.fprintf fmt "@[is_mem_init(%a,@ %a)@]" pp_expr0 e1 pp_expr0 e2
   | Pand (e1, e2) ->
     let op = Oand in
     let p = priority_of_op2 op in
     optparent fmt prio side p "%a %s %a" (aux Left p) e1 (string_of_op2 op) (aux Right p) e2
  in aux NoAssoc priority_min

(* -------------------------------------------------------------------- *)
let pp_glv ~debug pp_len pp_var fmt =
  let pp_ge = pp_ge ~debug in
  function
  | Lnone (_, ty) -> F.fprintf fmt "_ /* %a */" (pp_gtype pp_len) ty
  | Lvar x  -> pp_gvar_i pp_var fmt x
  | Lmem (al, ws, _, e) ->
    pp_mem_access (pp_ge pp_len pp_var) fmt al (Some ws) e
  | Laset(al, aa, ws, x, e) ->
    let ws = non_default_wsize (L.unloc x) ws in
    pp_arr_access (pp_gvar_i pp_var) (pp_ge pp_len pp_var) fmt al aa ws x e
  | Lasub(aa, ws, len, x, e) ->
    let ws = non_default_wsize (L.unloc x) ws in
    pp_arr_slice (pp_gvar_i pp_var) (pp_ge pp_len pp_var) pp_len fmt aa ws x e len


(* -------------------------------------------------------------------- *)
let pp_ges ~debug pp_len pp_var fmt es =
  Format.fprintf fmt "@[%a@]" (pp_list ",@ " (pp_ge ~debug pp_len pp_var)) es

(* -------------------------------------------------------------------- *)
let pp_glvs ~debug pp_len pp_var fmt lvs =
  if lvs != [] then
    Format.fprintf fmt "@[%a@] =@ " (pp_list ",@ " (pp_glv ~debug pp_len pp_var)) lvs

(* -------------------------------------------------------------------- *)
let pp_escape_string fmt =
  String.iter (function
      | '\\' -> F.fprintf fmt "\\\\"
      | '"' -> F.fprintf fmt "\\\""
      | c -> F.fprintf fmt "%c" c
    )

let rec pp_simple_attribute fmt =
  function
  | Annotations.Aint z -> Z.pp_print fmt z
  | Aid s -> F.fprintf fmt "%s" s
  | Astring s -> F.fprintf fmt "\"%a\"" pp_escape_string s
  | Aws ws -> F.fprintf fmt "%s" (string_of_ws ws)
  | Astruct a -> F.fprintf fmt "{%a}" pp_annotations a

and pp_attribute fmt = function
  | None -> ()
  | Some a -> Format.fprintf fmt "=%a" pp_simple_attribute (L.unloc a)

and pp_annotation fmt (k, v) =
  F.fprintf fmt "%s%a" (L.unloc k) pp_attribute v

and pp_annotations fmt a =
  Format.fprintf fmt "%a" (pp_list ",@ " pp_annotation) a

let pp_annotations fmt a =
  if a != [] then F.fprintf fmt "#[@[<hov>%a@]]@ " pp_annotations a

(* -------------------------------------------------------------------- *)
let pp_tag = E.(function
  | AT_none    -> ""
  | AT_keep    -> ":k"
  | AT_rename  -> ":r"
  | AT_inline  -> ":i"
  | AT_phinode -> ":φ")

let pp_align fmt = function
  | E.Align -> Format.fprintf fmt "#[align]@ "
  | E.NoAlign -> ()

let pp_optional_comment fmt s =
  if s <> "" then
    Format.fprintf fmt " /* %s */" s

let rec pp_gi ~debug pp_info pp_len pp_opn pp_var fmt i =
  F.fprintf fmt "%a" pp_info (i.i_loc, i.i_info);
  F.fprintf fmt "%a" pp_annotations i.i_annot;
  match i.i_desc with
  | Cassgn(x, tg, ty, Parr_init (ws, n)) ->
    F.fprintf fmt "@[<hov 2>ArrayInit(%a); /* length=%s*%a %a%s */@]"
      (pp_glv ~debug pp_len pp_var) x
      (string_of_ws ws) pp_len n
      (pp_gtype pp_len) ty
      (pp_tag tg)

  | Cassgn(x , tg, ty, e) ->
    F.fprintf fmt "@[<hov 2>%a =@ %a; /* %a%s */@]"
      (pp_glv ~debug pp_len pp_var) x
      (pp_ge ~debug pp_len pp_var) e
      (pp_gtype pp_len) ty
      (pp_tag tg)

  | Copn(x, t, o, e) ->
    F.fprintf fmt "@[<hov 2>%a%a#%a(%a);%a@]"
      (pp_glvs ~debug pp_len pp_var) x pp_cast_opn o pp_opn o
      (pp_ges ~debug pp_len pp_var) e
      pp_optional_comment (pp_tag t)

  | Csyscall(x, o, e) ->
      F.fprintf fmt "@[<hov 2>%a%s(%a);@]"
        (pp_glvs ~debug pp_len pp_var) x (pp_syscall o) (pp_ges ~debug pp_len pp_var) e

  | Cassert(msg, e) ->
    F.fprintf fmt "@[<hov 2>assert(\"%a\", %a);@]"
      pp_escape_string msg
     (pp_ga ~debug pp_len pp_var) e

  | Cif(e, c, []) ->
    F.fprintf fmt "@[<v>if %a %a@]"
      (pp_ge ~debug pp_len pp_var) e (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c

  | Cif(e, c1, c2) ->
    F.fprintf fmt "@[<v>if %a %a else %a@]"
      (pp_ge ~debug pp_len pp_var) e (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c1
      (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c2

  | Cfor(i, (dir, lo, hi), c) ->
    let dir, e1, e2 =
      if dir = UpTo then "to", lo, hi else "downto", hi, lo in
    F.fprintf fmt "@[<v>for %a = @[%a %s@ %a@] %a@]"
      (pp_gvar_i pp_var) i (pp_ge ~debug pp_len pp_var) e1 dir (pp_ge ~debug pp_len pp_var) e2
      (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c

  | Cwhile(a, [], e, ((iloc, _), info), c) ->
    F.fprintf fmt "@[<v>%awhile %a(%a) %a@]"
      pp_align a
      pp_info (iloc, info)
      (pp_ge ~debug pp_len pp_var) e
      (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c

  | Cwhile(a, c, e, ((iloc, _), info), []) ->
    F.fprintf fmt "@[<v>%awhile %a %a(%a)@]"
      pp_align a
      (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c
      pp_info (iloc, info)
      (pp_ge ~debug pp_len pp_var) e

  | Cwhile(a, c, e, ((iloc, _), info), c') ->
    F.fprintf fmt "@[<v>%awhile %a %a(%a) %a@]"
      pp_align a
      (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c
      pp_info (iloc, info)
      (pp_ge ~debug pp_len pp_var) e
      (pp_cblock ~debug pp_info pp_len pp_opn pp_var) c'

  | Ccall(x, f, e) ->
    let pp_x fmt = function
      | [] -> ()
      | x -> F.fprintf fmt "%a" (pp_glvs ~debug pp_len pp_var) x in
    F.fprintf fmt "@[<hov 2>%a%s(%a);@]"
      pp_x x f.fn_name (pp_ges ~debug pp_len pp_var) e

(* -------------------------------------------------------------------- *)
and pp_gc ~debug pp_info pp_len pp_opn pp_var fmt c =
  F.fprintf fmt "@[<v>%a@]" (pp_list "@ " (pp_gi ~debug pp_info pp_len pp_opn pp_var)) c

(* -------------------------------------------------------------------- *)
and pp_cblock ~debug pp_info pp_len pp_opn pp_var fmt c =
  F.fprintf fmt "{@   %a@ }"  (pp_gc ~debug pp_info pp_len pp_opn pp_var) c

(* -------------------------------------------------------------------- *)
let pp_ty_decl (pp_size:F.formatter -> 'size -> unit) fmt v =
  let w = Annotations.has_wint v.v_annot in
  F.fprintf fmt "%a %a" pp_kind v.v_kind (pp_gtype ?w pp_size) v.v_ty

let pp_var_decl pp_var pp_size fmt v =
  F.fprintf fmt "%a%a %a" pp_annotations v.v_annot (pp_ty_decl pp_size) v pp_var v

let pp_call_conv fmt =
  function
  | FInfo.Export -> Format.fprintf fmt "export@ "
  | FInfo.Internal -> Format.fprintf fmt "inline@ "
  | FInfo.Subroutine -> ()

let pp_return_type pp_size fmt =
  let pp fmt (a, d) =
    F.fprintf fmt "%a%a" pp_annotations a (pp_ty_decl pp_size) d
  in
  F.fprintf fmt "%a" (pp_list ",@ " pp)


let pp_contract ~debug pp_len pp_var fmt fc =
  let pp_vars fmt = F.fprintf fmt "@[%a@]" (pp_list ",@ " (pp_gvar_i pp_var)) in
  let pp_cond s fmt (_, e) =
    F.fprintf fmt "@ , %s = %a" s (pp_ga ~debug pp_len pp_var) e in
  let pp_conds s = pp_list "" (pp_cond s) in
  F.fprintf fmt "@[<v>#[safety =@   @[<v>{ args = {%a}@ , res = {%a}@ %a%a@ }@]]@ @]"
    pp_vars fc.f_iparams
    pp_vars fc.f_ires
    (pp_conds "requires") fc.f_pre
    (pp_conds "ensures") fc.f_post


let pp_ocontract ~debug pp_len pp_var fmt fc =
  Option.may (pp_contract ~debug pp_len pp_var fmt) fc

let pp_header_ pp_size pp_var fmt fd =
  let pp_vd =  pp_var_decl pp_var pp_size in
  let ret = List.map L.unloc fd.f_ret in
  let set_var_type x ty = GV.mk x.v_name x.v_kind ty x.v_dloc x.v_annot in
  F.fprintf fmt "fn %s @[(%a)@] -> @[(%a)@]"
    fd.f_name.fn_name
    (pp_list ",@ " pp_vd) fd.f_args
    (pp_return_type pp_size) (List.combine fd.f_ret_info.ret_annot (List.map2 set_var_type ret fd.f_tyout))

let pp_pfun ~debug pp_size pp_opn pp_var fmt fd =
  let ds = ScopeTree.get_declaration_sites fd in
  let pp_vd =  pp_var_decl pp_var pp_size in
  let pp_info fmt (n, _) =
    Miloc.find_default Spv.empty n ds
    |> Spv.iter (F.fprintf fmt "%a;@ " pp_vd)
  in
  let ret = List.map L.unloc fd.f_ret in
  let pp_ret fmt () =
    (* In the rare case where there is no instruction in the function,
       the results that are not arguments are not get properly declared
       by [pp_info]. We fix it here.
       These results are not initialized, so the function has no semantics,
       but at least printing is correct. *)
    if Miloc.is_empty ds then
      List.iter (fun x ->
          if not (List.mem x fd.f_args) then F.fprintf fmt "%a;@ " pp_vd x) ret;
    F.fprintf fmt "return @[%a@];"
      (pp_list ",@ " pp_var) ret in

  F.fprintf fmt "@[<v>%a%a%a%a {@   @[<v>%a@ %a@]@ }@]"
   pp_annotations fd.f_annot.f_user_annot
   (pp_ocontract ~debug pp_size pp_var) fd.f_contract
   pp_call_conv fd.f_cc
   (pp_header_ pp_size pp_var) fd
   (pp_gc ~debug pp_info pp_size pp_opn pp_var) fd.f_body
   pp_ret ()

let pp_noinfo _ _ = ()

let pp_gexpr ~debug pp_len pp_var fmt = function
  | GEword e -> pp_ge ~debug pp_len pp_var fmt e
  | GEarray es -> Format.fprintf fmt "{@[%a@]}" (pp_ges ~debug pp_len pp_var) es

let pp_pitem ~debug pp_len pp_opn pp_var =
  let aux fmt = function
   | MIfun fd -> pp_pfun ~debug pp_len pp_opn pp_var fmt fd
   | MIparam (x,e) ->
      F.fprintf fmt "%a = %a;"
        (pp_var_decl pp_var pp_len) x
        (pp_ge ~debug pp_len pp_var) e
   | MIglobal (x, e) ->
      F.fprintf fmt "%a%a %a = %a;"
        pp_annotations x.v_annot
        (pp_gtype pp_len) x.v_ty
        pp_var x
        (pp_gexpr ~debug pp_len pp_var) e
 in
  aux

let pp_pvar fmt x = F.fprintf fmt "%s.%s" x.v_name (string_of_uid x.v_id)
  (* F.fprintf fmt "%s" x.v_name *)

let rec pp_pexpr ~debug fmt e = pp_ge ~debug (pp_pexpr_ ~debug) pp_pvar fmt e
and pp_pexpr_ ~debug fmt (PE e) = pp_pexpr ~debug fmt e

let pp_ptype ~debug = pp_gtype (pp_pexpr_ ~debug)


let pp_eptype ~debug fmt ty =
  match ty with
  | ETbool -> Format.fprintf fmt "bool"
  | ETint -> Format.fprintf fmt "int"
  | ETword(sg, sz) ->
      let sg =
        match sg with
        | None -> "u"
        | Some sg -> if sg = Unsigned then "ui" else "si"
      in
      Format.fprintf fmt "%s%i" sg (int_of_ws sz)
  | ETarr(ws, len) ->
      Format.fprintf fmt "%a[%a]" (pp_btype ?w:None) (U ws) (pp_pexpr_ ~debug) len


let pp_plval ~debug = pp_glv ~debug (pp_pexpr_ ~debug) pp_pvar

let pp_pprog ~debug pd msfsize asmOp fmt p =
  let pp_opn = pp_opn pd msfsize asmOp in
  Format.fprintf fmt "@[<v>%a@]"
    (pp_list "@ @ " (pp_pitem ~debug (pp_pexpr_ ~debug) pp_opn pp_pvar)) (List.rev p)

let pp_header_ pp_var fmt fd =
  let pp_vd =  pp_var_decl pp_var pp_len in
  let ret = List.map L.unloc fd.f_ret in
  F.fprintf fmt "fn %s @[(%a)@] -> @[(%a)@]"
    fd.f_name.fn_name
    (pp_list ",@ " pp_vd) fd.f_args
    (pp_list ",@ " (pp_ty_decl pp_len)) ret

let pp_gmdecl pp_var pp_size fmt = function
  | Param pp | Glob pp ->
    F.fprintf fmt "%a"
      (pp_var_decl pp_var pp_size) pp
  | Fun pp ->
    F.fprintf fmt "@[fn %s @[(%a)@] -> @[(%a);@]"
      pp.name.fn_name
      (pp_list ",@ " (pp_gtype pp_size)) pp.fs_tyin
      (pp_list ",@ " (pp_gtype pp_size)) pp.fs_tyout

let pp_gmparams pp_var pp_size fmt l =
  match l with
  | [] -> ()
  | _ ->
    F.fprintf fmt "@[<v>with %a @]"
      (pp_list "@ " (pp_gmdecl pp_var pp_size)) l

let pp_gmarg pp_size fmt (arg: ('len,'info, 'asm) modulearg) =
  match arg with
  | MaParam pa ->
    F.fprintf fmt "%a" pp_size pa
  | MaGlob pa ->
    F.fprintf fmt "%s"  pa.pl_desc.v_name
  | MaFun pa ->
    F.fprintf fmt "%s" pa.f_name.fn_name

let pp_gmargs pp_size fmt = function
  | [] -> ()
  | l ->
    F.fprintf fmt "(@[<v>%a@])"
      (pp_list ",@," (pp_gmarg pp_size)) l

let rec pp_gmitem ~debug rr pp_len pp_opn pp_var fmt =
  function
  | MdItem it -> pp_pitem ~debug pp_len pp_opn pp_var fmt it
  | MdFunctor fd ->
    F.fprintf fmt "@[<v>module %s @[%a@] {@ @[<v>%a@]@ }@]"
      fd.functorname
      (pp_gmparams pp_var pp_len) fd.functorparams
      (pp_gmprog ~debug rr pp_len pp_opn pp_var) fd.functorbody
  | MdModApp fa ->
    F.fprintf fmt "@[<v>module %s = %s @[%a@]; @]"
      fa.ma_name fa.ma_func
      (pp_gmargs (pp_ge ~debug pp_len pp_var)) fa.ma_args

and pp_gmprog ~debug rr pp_len pp_opn pp_var fmt p =
  let p = if rr then List.rev p else p in
  F.fprintf fmt "@[<v>%a@]"
    (pp_list "@," (pp_gmitem ~debug rr pp_len pp_opn pp_var))
    p

let pp_mpprog ~debug pd msfsz asmOp fmt p =
  let pp_opn = pp_opn pd msfsz asmOp in
  Format.fprintf fmt "@[<v>%a@]"
    (pp_gmprog ~debug true (pp_pexpr_ ~debug) pp_opn pp_pvar) p

let pp_fun_ ~debug ?pp_locals ?(pp_info=pp_noinfo) pp_opn pp_var fmt fd =
  let pp_vd =  pp_var_decl pp_var pp_len in
  let pp_locals = Option.default (fun fmt -> Sv.iter (F.fprintf fmt "%a;@ " pp_vd)) pp_locals in
  let locals = locals fd in
  let ret = List.map L.unloc fd.f_ret in
  let pp_ret fmt () =
    F.fprintf fmt "return @[(%a)@];"
      (pp_list ",@ " pp_var) ret in
  F.fprintf fmt "@[<v>%a%a%a%a {@   @[<v>%a@ %a@ %a@]@ }@]"
   pp_annotations fd.f_annot.f_user_annot
   (pp_ocontract ~debug pp_len pp_var) fd.f_contract
   pp_call_conv fd.f_cc
   (pp_header_ pp_var) fd
   pp_locals locals
   (pp_gc ~debug pp_info pp_len pp_opn pp_var) fd.f_body
   pp_ret ()

let pp_fun ~debug ?pp_locals ?(pp_info=pp_noinfo) pp_opn pp_var fmt fd =
  pp_fun_ ~debug ?pp_locals ~pp_info pp_opn pp_var fmt fd

let pp_var ~debug =
    if debug then
      fun fmt x -> F.fprintf fmt "%s.%s" x.v_name (string_of_uid x.v_id)
    else
      fun fmt x -> F.fprintf fmt "%s" x.v_name

(* FIXME
let rec pp_module_summary ~debug pd msfsz asmOp fmt ms =
  let pp_int fmt i = Format.fprintf fmt "%i" i in
  let pp_glob_decl fmt (x, _) =
    pp_var_decl pp_pvar (pp_int) fmt x
  in
  let pp_modapp fmt fa =
    F.fprintf fmt "@[<v>module %s = %s @[%a@]; @]"
      fa.ma_name fa.ma_func
      (pp_gmargs (pp_ge ~debug (pp_int) pp_pvar)) fa.ma_args
  in
  F.fprintf fmt "Module name: %s\n Params: %a\n Globals: %a\n Renames: %a\n %a"
    ms.Mprog.name
    (pp_list "@ " (pp_gmdecl pp_pvar (pp_int))) ms.params
    (pp_list "@ " pp_glob_decl) ms.globs
    (pp_list "@ " (pp_modapp)) ms.renames
    (pp_list "@ " (pp_module_summary ~debug pd msfsz asmOp)) ms.imodules *)

let pp_dvar ~debug fmt x =
  let pp_dloc fmt d =
    if not (L.isdummy d) then F.fprintf fmt " (defined at %a)" L.pp_loc d
  in
  F.fprintf fmt "%a%a" (pp_var ~debug) x pp_dloc x.v_dloc

let pp_expr ~debug fmt e =
  pp_ge ~debug pp_len (pp_var ~debug) fmt e

let pp_eassert ~debug fmt e =
  pp_ga ~debug pp_len (pp_var ~debug) fmt e

let pp_lval ~debug fmt x =
  pp_glv ~debug pp_len (pp_var ~debug) fmt x

let pp_instr ~debug pd msfsize asmOp fmt i =
  let pp_opn = pp_opn pd msfsize asmOp in
  let pp_var = pp_var ~debug in
  pp_gi ~debug pp_noinfo pp_len pp_opn pp_var fmt i

let pp_stmt ~debug pd msfsize asmOp fmt i =
  let pp_opn = pp_opn pd msfsize asmOp in
  let pp_var = pp_var ~debug in
  pp_gc ~debug pp_noinfo pp_len pp_opn pp_var fmt i

let pp_header ~debug fmt fd =
  let pp_var = pp_var ~debug in
  pp_header_ pp_var fmt fd

let pp_ifunc ~debug pp_info pd msfsize asmOp fmt fd =
  let pp_opn = pp_opn pd msfsize asmOp in
  let pp_var = pp_var ~debug in
  pp_fun_ ~debug ~pp_info pp_opn pp_var fmt fd

let pp_func ~debug pd msfsize asmOp fmt fd =
  let pp_opn = pp_opn pd msfsize asmOp in
  let pp_var = pp_var ~debug in
  pp_fun_ ~debug pp_opn pp_var fmt fd

let pp_glob pp_var fmt (x, gd) =
  let pp_gd fmt gd =
    match gd with
    | Global.Gword(ws,w) ->
      Format.fprintf fmt "%a" pp_print_X (Conv.z_of_word ws w)
    | Global.Garr(p, t) ->
      let _, t = Conv.to_array x.v_ty p t in
      Format.fprintf fmt "@[{%a}@]"
        (pp_list ",@ " pp_print_X)
        (Array.to_list t)  in
  Format.fprintf fmt "@[%a%a %a =@ %a;@]"
    pp_annotations x.v_annot
    (pp_gtype pp_len) x.v_ty
    pp_var x pp_gd gd

let pp_globs pp_var fmt gds =
  Format.fprintf fmt "@[<v>%a@]"
    (pp_list "@ @ " (pp_glob pp_var)) (List.rev gds)

let pp_iprog ~debug pp_info pd msfsize asmOp fmt (gd, funcs) =
  let pp_opn = pp_opn pd msfsize asmOp in
  let pp_var = pp_var ~debug in
  Format.fprintf fmt "@[<v>%a@ %a@]"
     (pp_globs pp_var) gd
     (pp_list "@ @ " (pp_fun_ ~debug ~pp_info pp_opn pp_var)) (List.rev funcs)

let pp_prog ~debug pd msfsize asmOp fmt ((gd, funcs):('info, 'asm) Prog.prog) =
  let pp_opn = pp_opn pd msfsize asmOp in
  let pp_var = pp_var ~debug in
  Format.fprintf fmt "@[<v>%a@ %a@]"
     (pp_globs pp_var) gd
     (pp_list "@ @ " (pp_fun_ ~debug pp_opn pp_var)) (List.rev funcs)

let pp_to_save ~debug fmt (x, ofs) =
  Format.fprintf fmt "%a/%a" (pp_var ~debug) (Conv.var_of_cvar x) Z.pp_print (Conv.z_of_cz ofs)

let pp_saved_stack ~debug fmt = function
  | Expr.SavedStackNone  -> Format.fprintf fmt "none"
  | Expr.SavedStackReg x -> Format.fprintf fmt "in reg %a" (pp_var ~debug) (Conv.var_of_cvar x)
  | Expr.SavedStackStk z -> Format.fprintf fmt "in stack %a" Z.pp_print (Conv.z_of_cz z)


let pp_tmp_option ~debug =
   Format.pp_print_option (fun fmt x -> Format.fprintf fmt " [tmp = %a]" (pp_var ~debug) (Conv.var_of_cvar x))

let pp_ra_call ~debug =
  Format.pp_print_option (fun fmt ra_call -> Format.fprintf fmt "%a -> " (pp_var ~debug) (Conv.var_of_cvar ra_call))

let pp_ra_return ~debug =
  Format.pp_print_option (fun fmt ra_return -> Format.fprintf fmt " -> %a" (pp_var ~debug) (Conv.var_of_cvar ra_return))

let pp_return_address ~debug fmt = function
  | Expr.RAreg (x, o) ->
    Format.fprintf fmt "%a%a" (pp_var ~debug) (Conv.var_of_cvar x) (pp_tmp_option ~debug) o

  | Expr.RAstack(ra_call, ra_return, z, o) ->
    Format.fprintf fmt "%aRSP + %a%a%a"
      (pp_ra_call ~debug) ra_call Z.pp_print (Conv.z_of_cz z)
      (pp_tmp_option ~debug) o
      (pp_ra_return ~debug) ra_return

  | Expr.RAnone   -> Format.fprintf fmt "_"

let pp_sprog ~debug pd msfsize asmOp fmt ((funcs, p_extra):('info, 'asm) Prog.sprog) =
  let pp_opn = pp_opn pd msfsize asmOp in
  let pp_var = pp_var ~debug in
  let pp_f_extra fmt f_extra =
    Format.fprintf fmt "/* @[<v>alignment = %s; argument alignment = [%a];@ stack size = %a + %a; max stack size = %a;@ max call depth = %a;@ saved register = @[%a@];@ saved stack = %a;@ return_addr = %a@] */"
      (string_of_ws f_extra.Expr.sf_align)
      (pp_list ", " pp_wsize) (f_extra.Expr.sf_align_args)
      Z.pp_print (Conv.z_of_cz f_extra.Expr.sf_stk_sz)
      Z.pp_print (Conv.z_of_cz f_extra.Expr.sf_stk_extra_sz)
      Z.pp_print (Conv.z_of_cz f_extra.Expr.sf_stk_max)
      Z.pp_print (Conv.z_of_cz f_extra.Expr.sf_max_call_depth)
      (pp_list ",@ " (pp_to_save ~debug)) (f_extra.Expr.sf_to_save)
      (pp_saved_stack ~debug) (f_extra.Expr.sf_save_stack)
      (pp_return_address ~debug)  (f_extra.Expr.sf_return_address)
  in
  let pp_fun fmt (f_extra,f) =
    Format.fprintf fmt "@[<v>%a@ %a@]" pp_f_extra f_extra (pp_fun_ ~debug pp_opn pp_var) f in
  let pp_p_extra fmt p_extra =
    Format.fprintf fmt "global data:@    %a" pp_datas p_extra.Expr.sp_globs in
  Format.fprintf fmt "@[<v>%a@ %a@]"
     pp_p_extra p_extra
     (pp_list "@ @ " pp_fun) (List.rev funcs)

(* ----------------------------------------------------------------------- *)

let pp_warning_msg fmt = function
  | Compiler_util.Use_lea -> Format.fprintf fmt "LEA instruction is used"

let pp_err ~debug fmt (pp_e : Compiler_util.pp_error) =
  let pp_var =
    if debug then pp_dvar ~debug else pp_var ~debug
  in
  let rec pp_err fmt pp_e =
    match pp_e with
    | Compiler_util.PPEstring s -> Format.fprintf fmt "%s" s
    | Compiler_util.PPEz z -> Format.fprintf fmt "%a" Z.pp_print (Conv.z_of_cz z)
    | Compiler_util.PPEvar v -> Format.fprintf fmt "%a" pp_var (Conv.var_of_cvar v)
    | Compiler_util.PPEvarinfo loc ->
      Format.fprintf fmt "%a" L.pp_loc loc
    | Compiler_util.PPElval x ->
       x |> Conv.lval_of_clval |>
       pp_glv ~debug pp_len pp_var fmt
    | Compiler_util.PPEfunname fn -> Format.fprintf fmt "%s" fn.fn_name
    | Compiler_util.PPEiinfo ii ->
      let i_loc, _ = ii in
      Format.fprintf fmt "%a" L.pp_iloc i_loc
    | Compiler_util.PPEfuninfo fi ->
      let (f_loc, _, _, _) = fi in
      Format.fprintf fmt "%a" L.pp_sloc f_loc
    | Compiler_util.PPEexpr e ->
      let e = Conv.expr_of_cexpr e in
      pp_expr ~debug fmt e
    | Compiler_util.PPErexpr e ->
       PrintFexpr.pp_rexpr fmt e
    | Compiler_util.PPEfexpr e ->
       PrintFexpr.pp_fexpr fmt e
    | Compiler_util.PPEbox (box, pp_e) ->
      begin match box with
      | Compiler_util.Hbox -> Format.fprintf fmt "@[<h>%a@]" (pp_list "@ " pp_err) pp_e
      | Compiler_util.Vbox -> Format.fprintf fmt "@[<v>%a@]" (pp_list "@ " pp_err) pp_e
      | Compiler_util.HoVbox -> Format.fprintf fmt "@[<hov>%a@]" (pp_list "@ " pp_err) pp_e
      | Compiler_util.Nobox -> Format.fprintf fmt "%a" (pp_list "" pp_err) pp_e
      end
    | Compiler_util.PPEbreak -> Format.fprintf fmt "@ "
    | Compiler_util.PPEhighlight pp_e -> pp_print_bold_red pp_err fmt pp_e
  in
  pp_err fmt pp_e
