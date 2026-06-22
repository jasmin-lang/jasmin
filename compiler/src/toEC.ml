open Utils
open Architecture
open Wsize
open Prog
open Operators
open PrintCommon

type amodel =
  | ArrayOld
  | WArray
  | BArray

(* How a Jasmin global variable is extracted: either as an EasyCrypt
   abbreviation, or as an EasyCrypt operator declared with the given options
   (the options are not interpreted, they are printed as such between brackets:
   "op [opaque] x = e."). *)
type gmodel =
  | GlobAbbrev
  | GlobOp of string

let string_of_gmodel = function
  | GlobAbbrev -> "abbrev"
  | GlobOp "" -> "op"
  | GlobOp opts when String.contains opts ' ' -> Format.asprintf "op=%S" opts
  | GlobOp opts -> Format.asprintf "op=%s" opts

(* How the machine words of global variables are printed: as signed integers
   (in [-2^(n-1), 2^(n-1))) or as unsigned ones (in [0, 2^n)).  The two are
   equal modulo 2^n, so this does not change the meaning of the extracted
   model; unsigned values avoid the unary minus, which is convenient when the
   tables are used by reduction. *)
type gsign =
  | GlobSigned
  | GlobUnsigned

let string_of_gsign = function
  | GlobSigned -> "signed"
  | GlobUnsigned -> "unsigned"

(* How global variables are extracted, as given by the --global-model
   command-line option of jasmin2ec. *)
type global_options = {
  gmodel : gmodel;
  gsign : gsign;
}

let default_global_options = { gmodel = GlobAbbrev; gsign = GlobSigned }

(* Extraction of a global variable can be selected by an annotation on its
   declaration:
     #[abbrev]                    u64 g = 1;   (* abbrev g = ... *)
     #[op]                        u64 g = 1;   (* op g = ... *)
     #[op=opaque]                 u64 g = 1;   (* op [opaque] g = ... *)
     #[op="opaque smt_opaque"]    u64 g = 1;   (* op [opaque smt_opaque] g = ... *)
   When no such annotation is given, the default given on the command line is
   used. *)
let gmodel_of_annot annot =
  let op_options =
    Annot.on_attribute
      ~on_empty:(fun _loc _nid () -> "")
      ~on_id:(fun _loc _nid s -> s)
      ~on_string:(fun _loc _nid s -> s)
      (fun loc nid ->
        Annot.error ~loc
          "attribute for “%s” should be the options of the operator, given as \
           an identifier or a string" nid)
  in
  Annot.ensure_uniq
    [ ("abbrev", fun a -> Annot.none a; GlobAbbrev);
      ("op", fun a -> GlobOp (op_options a)) ]
    annot

(* The printing of the machine words of a global variable can be
   selected by an annotation on its declaration:
     #[sign=signed]      u64 g = -1;   (* W64.of_int (-1) *)
     #[sign=unsigned]    u64 g = -1;   (* W64.of_int 18446744073709551615 *)
   When no such annotation is given, the default given on the command line is
   used. *)
let gsign_of_annot annot =
  Annot.ensure_uniq1 "sign"
    (Annot.filter_string_list None
       [ ("signed", GlobSigned); ("unsigned", GlobUnsigned) ])
    annot

let ws2bytes ws = (int_of_ws ws) / 8

module Ws = struct
  type t = wsize
  let compare = compare
end

module WsInt = Set.Make2(Ws)(BatInt)
module Swi = WsInt.Product

(* ------------------------------------------------------------------- *)
(* Array theories in eclib *)

type arraywords = {
  sizew: int; (* in bytes *)
  sizea: int;
}

type subarray = {
  sizes: int;
  sizeb: int;
}

type subarraydirect = {
  sizew: int; (* in bytes *)
  sizes: int;
  sizeb: int;
}

type subarraycast = {
  sizews: int; (* in bytes *)
  sizewb: int; (* in bytes *)
  sizes: int;
  sizeb: int;
}

type arrayaccesscast = {
  sizews: int; (* in bytes *)
  sizewb: int; (* in bytes *)
  sizeb: int;
}

type array_theory =
  | Array of int
  | WArray of int
  | ArrayWords of arraywords
  | SubArray of subarray
  | SubArrayDirect of subarraydirect
  | SubArrayCast of subarraycast
  | ArrayAccessCast of arrayaccesscast
  | ByteArray of int
  | SubByteArray of subarray

module ATcmp = struct
  type t = array_theory
  let compare = compare
end

module Sarraytheory = Set.Make(ATcmp)

(* ------------------------------------------------------------------- *)
(* Easycrypt keywords (and extraction "pseudo-keywords") *)

(* FIXME: generate this list automatically *)
(* Adapted from EasyCrypt source file src/ecLexer.mll *)
let ec_keyword =
 [ "admit"
 ; "admitted"

 ; "forall"
 ; "exists"
 ; "fun"
 ; "glob"
 ; "let"
 ; "in"
 ; "for"
 ; "var"
 ; "proc"
 ; "if"
 ; "is"
 ; "match"
 ; "then"
 ; "else"
 ; "elif"
 ; "match"
 ; "for"
 ; "while"
 ; "raise"
 ; "assert" (* No longer a keyword since 2026.03 *)
 ; "return"
 ; "res"
 ; "equiv"
 ; "hoare"
 ; "ehoare"
 ; "phoare"
 ; "islossless"
 ; "async"

 ; "try"
 ; "first"
 ; "last"
 ; "do"
 ; "expect"
 ; "extens"

 (* Lambda tactics *)
 ; "beta"
 ; "iota"
 ; "zeta"
 ; "eta"
 ; "logic"
 ; "delta"
 ; "simplify"
 ; "cbv"
 ; "congr"

 (* Logic tactics *)
 ; "change"
 ; "split"
 ; "left"
 ; "right"
 ; "case"

 ; "pose"
 ; "gen"
 ; "have"
 ; "suff"
 ; "elim"
 ; "exlim"
 ; "ecall"
 ; "clear"
 ; "wlog"

 ; "idassign"

 (* Auto tactics *)
 ; "apply"
 ; "rewrite"
 ; "rwnormal"
 ; "subst"
 ; "progress"
 ; "trivial"
 ; "auto"

 (* Other tactics *)
 ; "idtac"
 ; "move"
 ; "modpath"
 ; "field"
 ; "fieldeq"
 ; "ring"
 ; "ringeq"
 ; "algebra"

 ; "exact"
 ; "assumption"
 ; "smt"
 ; "coq"
 ; "check"
 ; "edit"
 ; "fix"
 ; "by"
 ; "reflexivity"
 ; "done"
 ; "solve"

 (* PHL: tactics *)
 ; "replace"
 ; "transitivity"
 ; "symmetry"
 ; "seq"
 ; "wp"
 ; "sp"
 ; "sim"
 ; "skip"
 ; "call"
 ; "rcondt"
 ; "rcondf"
 ; "swap"
 ; "cfold"
 ; "rnd"
 ; "rndsem"
 ; "pr_bounded"
 ; "bypr"
 ; "byphoare"
 ; "byehoare"
 ; "byequiv"
 ; "byupto"
 ; "fel"

 ; "conseq"
 ; "exfalso"
 ; "inline"
 ; "outline"
 ; "interleave"
 ; "alias"
 ; "weakmem"
 ; "fission"
 ; "fusion"
 ; "unroll"
 ; "splitwhile"
 ; "kill"
 ; "eager"

 ; "array"
 ; "bind"
 ; "circuit"
 ; "bitstring"
 ; "axiom"
 ; "axiomatized"
 ; "lemma"
 ; "realize"
 ; "proof"
 ; "qed"
 ; "abort"
 ; "goal"
 ; "end"
 ; "from"
 ; "import"
 ; "export"
 ; "include"
 ; "local"
 ; "global"
 ; "declare"
 ; "hint"
 ; "module"
 ; "of"
 ; "const"
 ; "op"
 ; "exception"
 ; "pred"
 ; "inductive"
 ; "notation"
 ; "abbrev"
 ; "require"
 ; "theory"
 ; "abstract"
 ; "section"
 ; "subtype"
 ; "type"
 ; "class" (* No longer a keyword since 2026.02 *)
 ; "instance"
 ; "print"
 ; "search"
 ; "locate"
 ; "as"
 ; "Pr"
 ; "clone"
 ; "with"
 ; "rename"
 ; "prover"
 ; "timeout"
 ; "why3"
 ; "dump"
 ; "remove"
 ; "exit"

 ; "fail"
 ; "time"
 ; "undo"
 ; "debug"
 ; "pragma"

 ; "Top"
 ; "Self" ]

let syscall_mod_arg = "SC"
let syscall_mod_sig = "Syscall_t"
let syscall_mod     = "Syscall"
let internal_keyword =
  [ "safe"; "leakages"; syscall_mod_arg; syscall_mod_sig; syscall_mod ]

let keywords =
  Ss.union (Ss.of_list ec_keyword) (Ss.of_list internal_keyword)

(* ------------------------------------------------------------------- *)
(* Easycrypt very simplified (and incomplete) AST. *)
type ec_op2 =
    | ArrayGet
    | Plus
    | Infix of string
    | Prefix of string

type ec_op3 =
    | Ternary
    | If
    | InORange

type ec_ident = string list

type ec_expr =
    | Econst of Z.t (* int. literal *)
    | Ebool of bool (* bool literal *)
    | Eident of ec_ident (* variable *)
    | Eapp of ec_expr * ec_expr list (* op. application *)
    | Efun1 of string * ec_expr (* fun s => expr *)
    | Eop2 of ec_op2 * ec_expr * ec_expr (* binary operator *)
    | Eop3 of ec_op3 * ec_expr * ec_expr * ec_expr (* ternary operator *)
    | Elist of ec_expr list (* list litteral *)
    | Etuple of ec_expr list (* tuple litteral *)

type ec_lvalue =
    | LvIdent of ec_ident
    | LvArrItem of ec_ident * ec_expr

type ec_lvalues = ec_lvalue list

type ec_instr =
    | ESasgn of ec_lvalues * ec_expr
    | EScall of ec_lvalues * ec_ident * ec_expr list
    | ESsample of ec_lvalues * ec_expr
    | ESif of ec_expr * ec_stmt * ec_stmt
    | ESwhile of ec_expr * ec_stmt
    | ESreturn of ec_expr
    | EScomment of string (* comment line *)

and ec_stmt = ec_instr list

type ec_ty = string

type ec_var = string * ec_ty

type ec_fun_decl = {
    fname: string;
    args: ec_var list;
    rtys: ec_ty list;
}
type ec_fun = {
    decl: ec_fun_decl;
    locals: ec_var list;
    stmt: ec_stmt;
}

type ec_fun_eq = {
    new_fun: string;
    old_fun: string;
}

type ec_item_eq = 
  | IEfun of ec_fun
  | IEmod of string * string * ec_fun_eq list 

type ec_modty = string

type ec_module_type = {
    name: ec_modty;
    funs: ec_fun_decl list;
}

type ec_module = {
    name: string;
    params: (string * ec_modty) list;
    ty: ec_modty option;
    vars: (string * string) list;
    funs: ec_fun list;
}

type ec_module_eq = {
    name: string;
    params: (string * ec_modty) list;
    ty: ec_modty option;
    vars: (string * string) list;
    funs: ec_item_eq list;
}

type ec_item =
    | IrequireImport of string list
    | Iimport of string list
    | IfromRequireImport of string * (string list)
    | Iabbrev of string * ec_expr
    | Iop of string * string * ec_expr
    | ImoduleType of ec_module_type
    | Imodule of ec_module
    | ImoduleEq of ec_module_eq
    | Itheory of bool * string
    | EndTheory of string
    | IopA of string * ec_modty
    | Iclone of string * string * ((string * ec_expr) list)
type ec_prog = ec_item list


(* ------------------------------------------------------------------- *)
(* env: state of extraction *)

module type EnvT = sig
  type t
  val pd: t -> Wsize.wsize
  val msfsz: t -> Wsize.wsize
  val arch: t -> architecture
  val randombytes: t -> (wsize * int) list
  val set_fun: t -> ('a, 'b) func -> t
  val add_Array: t -> int -> unit
  val add_WArray: t -> int -> unit
  val add_ArrayWords: t -> int -> int -> unit
  val add_BArray: t -> int -> unit
  val add_SBArray: t -> subarray -> unit
  val add_SubArray: t -> int -> int -> unit
  val add_SubArrayDirect: t -> int -> int -> int -> unit
  val add_SubArrayCast: t -> int -> int -> int -> int -> unit
  val add_ArrayAccessCast: t -> int -> int -> int -> unit
  val add_randombytes: t -> wsize -> int -> unit
  val add_jarray: t -> Wsize.wsize -> int -> unit
  val empty: architecture -> Wsize.wsize -> Wsize.wsize -> Sarraytheory.t ref -> t
  val create_name: t -> string -> string
  val array_theories: t -> Sarraytheory.t
  val get_funtype: t -> funname -> (ty list * ty list)
  val get_funname: t -> funname -> string
  val create_aux: t -> string -> ec_ty -> string
  val reuse_aux: t -> string -> ec_ty -> string
  val new_aux_range: t -> t
  val new_fun: t -> t
  val set_var: t -> var -> t
  val get_varname: t -> var -> string
  val set_module: t -> string -> string list -> t * string
  val get_module: t -> string -> string list * string
  val exit_module: t -> string -> t
  val get_module_funcs: t -> string -> funname list
  val get_module_vars: t -> string -> var list
  val add_module_fun: t -> string -> funname -> t
  val add_module_var: t -> string -> var -> t
  val set_fun_mod: t -> funname -> funname -> string -> t
  val set_var_mod: t -> var -> var -> string -> t
  val set_fun_fsig: t -> string -> int Mprog.funsig -> t
  val rename_fun: t -> int Mprog.funsig -> string -> t
  val aux_vars: t -> (string * string) list
end


module Env: EnvT = struct
  module PTcmp = struct
    type t = ec_var
    let compare = compare
  end

  module Mpty = Map.Make (PTcmp)

  module Ms = Map.Make (String)

  type t = {
      arch: architecture;
      pd: Wsize.wsize;
      msfsz: Wsize.wsize;
      (* All names: functions, global variables, arguments, local variables, aux variables *)
      alls: Ss.t ref;
      (* All variables, excluding aux: global, argument, local variables *)
      vars: string Mv.t;
      funs: (string * (ty list * ty list)) Mf.t;
      modules: (string list * string) Ms.t;
      module_funs: funname list Ms.t;
      module_vars: var list Ms.t;
      array_theories: Sarraytheory.t ref;
      (* aux variables: intermediate variables introduced by extraction.
        aux variables have a prefix in their name that identifies their use
        (such as jasmin assignments, for loop bounds, intermediate leakage variables).
        - auxv: for each (prefix, type), the list of all aux (used for variable declaration).
        - count: number of currently live aux variables for each (prefix, type).
        *)
      auxv: string BatVect.t Mpty.t ref;
      mutable count: int Mpty.t;
      randombytes: Swi.t ref;
    }


  let pd env = env.pd

  let msfsz env = env.msfsz

  let arch env = env.arch

  let randombytes env = Swi.elements !(env.randombytes)

  let array_theories env = !(env.array_theories)

  let add_Array env n =
    env.array_theories := Sarraytheory.add (Array n) !(env.array_theories)

  let add_BArray env size =
    env.array_theories := Sarraytheory.add (ByteArray size) !(env.array_theories)

  let add_SBArray env (s:subarray) =
    add_BArray env s.sizeb;
    add_BArray env s.sizes;
    env.array_theories := Sarraytheory.add (SubByteArray s) !(env.array_theories)

  let add_WArray env n =
    env.array_theories := Sarraytheory.add (WArray n) !(env.array_theories)

  let add_ArrayWords env sizew sizea =
    add_Array env sizea;
    add_WArray env (sizew*sizea);
    env.array_theories := Sarraytheory.add (ArrayWords {sizew; sizea}) !(env.array_theories)

  let add_SubArray env sizes sizeb =
    add_Array env sizes;
    add_Array env sizeb;
    env.array_theories := Sarraytheory.add (SubArray {sizes; sizeb}) !(env.array_theories)

  let add_SubArrayDirect env sizew sizes sizeb =
    add_ArrayWords env sizew sizes;
    add_ArrayWords env sizew sizeb;
    env.array_theories := Sarraytheory.add (SubArrayDirect {sizew; sizes; sizeb}) !(env.array_theories)

  let add_SubArrayCast env sizews sizewb sizes sizeb =
    add_ArrayWords env sizews sizes;
    add_ArrayWords env sizewb sizeb;
    env.array_theories := Sarraytheory.add (SubArrayCast {sizews; sizewb; sizes; sizeb}) !(env.array_theories)

  let add_ArrayAccessCast env sizews sizewb sizeb =
    add_ArrayWords env sizewb sizeb;
    env.array_theories := Sarraytheory.add (ArrayAccessCast {sizews; sizewb; sizeb}) !(env.array_theories)

  let add_randombytes env ws n = env.randombytes := Swi.add (ws, n) !(env.randombytes)

  let add_jarray env ws n =
    let ats = Sarraytheory.add (Array n) !(env.array_theories) in
    env.array_theories := Sarraytheory.add (WArray (arr_size ws n)) ats

  let create_name env s =
    if not (Ss.mem s !(env.alls)) then s
    else
      let rec aux i =
        let s = Format.sprintf "%s_%i" s i in
        if Ss.mem s !(env.alls) then aux (i+1)
        else s in
      aux 0

  let mkname env n =
    n |> String.uncapitalize_ascii |> escape |> create_name env
  
  let mkname_mod n =
    n |> String.capitalize_ascii |> escape

  let set_var env x =
    let s = mkname env x.v_name in
    { env with
      alls = ref (Ss.add s !(env.alls));
      vars = Mv.add x s env.vars }

  let get_varname env v = 
    try Mv.find v env.vars 
     with Not_found -> 
      Mv.filter (fun v' _ -> v'.v_name = v.v_name) env.vars |> Mv.choose |> snd (*FIXME*)

  let empty arch pd msfsz array_theories =
    {
      arch;
      pd;
      msfsz;
      alls = ref keywords;
      vars = Mv.empty;
      funs = Mf.empty;
      modules = Ms.empty;
      module_funs = Ms.empty;
      module_vars = Ms.empty;
      array_theories;
      auxv  = ref Mpty.empty;
      count = Mpty.empty;
      randombytes = ref Swi.empty;
    }

  let set_fun env fd =
    let s = mkname env fd.f_name.fn_name in
    let funs =
      Mf.add fd.f_name (s, (fd.f_tyout, fd.f_tyin)) env.funs in
    { env with funs; alls = ref (Ss.add s !(env.alls)) }



  let get_fun env f = 
    try Mf.find f env.funs 
    with Not_found -> 
      Mf.filter (fun k _ -> k.fn_name = f.fn_name) env.funs |> Mf.choose |> snd (*FIXME*)

  let get_funtype env f = snd (get_fun env f)

  let get_funname env f = fst (get_fun env f)


    let set_fun_fsig env m (fsig: int Mprog.funsig) =
    let s = mkname env fsig.name.fn_name in
    let s = if m = "" then s else m ^ "." ^ s in
    let funs =
      Mf.add fsig.name (s, (fsig.fs_tyout, fsig.fs_tyin)) env.funs in
    { env with funs; alls = ref (Ss.add s !(env.alls)) }
  
  let rename_fun env (fsig: int Mprog.funsig) new_name =
    let funs =
      Mf.add fsig.name (new_name, (fsig.fs_tyout, fsig.fs_tyin)) env.funs in
    { env with funs; alls = ref (Ss.add new_name !(env.alls)) }

  let get_module env m = 
    Ms.find m env.modules 

  let get_module_funcs env m = 
    Ms.find_default [] m env.module_funs

  let get_module_vars env m = 
    Ms.find_default [] m env.module_vars

  let add_module_fun env m f =
    let mod_funcs = get_module_funcs env m in
    let mod_funcs = f :: mod_funcs in
    let module_funs = Ms.add m mod_funcs env.module_funs in    
    {env with module_funs}

  let add_module_var env m v =
    let mod_vars = get_module_vars env m in
    let mod_vars = v :: mod_vars in
    let module_vars = Ms.add m mod_vars env.module_vars in    
    {env with module_vars}
  let set_module env m args = 
    let name = mkname_mod m in
    { env with modules = Ms.add m (args,name) env.modules }, name
  
  let exit_module env m =
    let m_funs = get_module_funcs env m in
    let m_vars = get_module_vars env m in
    let mname = get_module env m |> snd in
    let env = List.fold_left (fun env f ->
      let fname = get_funname env f in
      let ftype = get_funtype env f in
      let funs = Mf.add f (mname^".M."^fname, ftype) env.funs in
      {env with funs}
    ) env m_funs in
    List.fold_left (fun env v ->
      let vname = get_varname env v in
      let vars = Mv.add v  (mname^"."^vname) env.vars in
      {env with vars}
    ) env m_vars


  let set_fun_mod env f old_f m =
    let mod_f = get_funname env old_f in
    let ftype = get_funtype env old_f in
    let fsplit = String.split_on_char '.' mod_f in
    let mname = get_module env m |> snd in
    let fsplit = String.concat "." (List.modify_at 0 (fun _ -> mname) fsplit) in
    let funs = Mf.add f (fsplit, ftype) env.funs in
    {env with funs;}

  let set_var_mod env v old_v m =
    let mod_v = get_varname env old_v in
    let vsplit = String.split_on_char '.' mod_v in
    let mname = get_module env m |> snd in
    let vsplit = String.concat "." (List.modify_at 0 (fun _ -> mname) vsplit) in
    let vars = Mv.add v vsplit env.vars in
    {env with vars;}

  (*
    Auxiliary variables created by "create_aux" have the given prefix and their
    name, and are declared with the given type. Each created variable is
    guaranteed to be unique for all create_aux calls with **the same env**
    and (recursively) with **envs further derived by new_aux_range**.
    However, aux var may be resued across other env (e.g. in two sibling
    envs created by two calls to new_aux_range on the same env).

    This is implemented by keeping a per-env count of created (prefix, ty) auxs
    (env.count), while env.auxv tracks the complete list of created aux in the
    whole function (for re-used and initial declaration).
    new_aux_range copies env.count, ensuring that we don't reuse variables
    already created for this env, but that different calls to new_aux_range do
    not share the same env.count (hence may use the same auxs).
  *)
  let create_aux env prefix ty =
    let i = try Mpty.find (prefix, ty) env.count with Not_found -> 0 in
    let l = try Mpty.find (prefix, ty) !(env.auxv) with Not_found -> BatVect.empty in
    env.count <- Mpty.add (prefix,ty) (i+1) env.count;
    if i < BatVect.length l then begin
      BatVect.get l i
    end else begin
      let aux = create_name env prefix in
      env.auxv := Mpty.add (prefix, ty) (BatVect.append aux l) !(env.auxv);
      env.alls := Ss.add aux !(env.alls);
      aux
    end

  (* Return the last created aux for (prefix, ty) in this env. *)
  let reuse_aux env prefix ty =
    let i = Mpty.find (prefix, ty) env.count in
    let l = Mpty.find (prefix, ty) !(env.auxv) in
    BatVect.get l (i-1)

  let new_aux_range env = { env with count = env.count }

  let new_fun env = { env with count = Mpty.empty; auxv = ref Mpty.empty}

  let aux_vars env  =
    let unpack_vars ((_, ty), vars) = List.map (fun v -> (v, ty)) (BatVect.to_list vars) in
    List.flatten (List.map unpack_vars (Mpty.bindings !(env.auxv)))
end

let check_array env x =
  match (L.unloc x).v_ty with
  | Arr(ws, n) ->
      Sarraytheory.mem (Array n) (Env.array_theories env) &&
      Sarraytheory.mem (WArray (arr_size ws n)) (Env.array_theories env)
  | _ -> true

(* ------------------------------------------------------------------- *)
(* Formatting to string helpers *)

(* we print negative lengths with a "m"-prefix to create valid module names *)
let pp_length fmt i =
  if i < 0 then
    Format.fprintf fmt "m%d" (-i)
  else
    Format.fprintf fmt "%d" i

let fmt_array_theory at = match at with
  | Array n -> Format.asprintf "Array%a" pp_length n
  | WArray n -> Format.asprintf "WArray%a" pp_length n
  | ArrayWords aw -> Format.asprintf "ArrayWords%aW%i" pp_length aw.sizea (8*aw.sizew)
  | SubArray x -> Format.asprintf "SubArray%a_%a" pp_length x.sizes pp_length x.sizeb
  | SubArrayDirect x -> Format.asprintf "SubArrayDirect%a_%aW%i" pp_length x.sizes pp_length x.sizeb (8*x.sizew)
  | SubArrayCast x -> Format.asprintf "SubArrayDirect%aW%i_%aW%i" pp_length x.sizes (8*x.sizews) pp_length x.sizeb (8*x.sizewb)
  | ArrayAccessCast x -> Format.asprintf "ArrayAccessCastW%i_%aW%i" (8*x.sizews) pp_length x.sizeb (8*x.sizewb)
  | ByteArray n -> Format.asprintf "BArray%a" pp_length n
  | SubByteArray x -> Format.asprintf "SBArray%a_%a" pp_length x.sizeb pp_length x.sizes

let fmt_Wsz sz = Format.asprintf "W%i" (int_of_ws sz)

let fmt_op2 fmt op =
  let fmt_signed fmt ws is = function
    | Cmp_w (Signed, _)   -> Format.fprintf fmt "\\s%s" ws
    | Cmp_w (Unsigned, _) -> Format.fprintf fmt "\\u%s" ws
    | _                     -> Format.fprintf fmt "%s" is
  in
  let fmt_div fmt ws uints sints sg k =
    match sg, k with
    | Signed, Op_w _   -> Format.fprintf fmt "\\s%s" ws
    | Unsigned, Op_w _ -> Format.fprintf fmt "\\u%s" ws
    | Signed, Op_int   -> Format.fprintf fmt "%s" sints
    | Unsigned, Op_int -> Format.fprintf fmt "%s" uints
  in

  let fmt_vop2 fmt (s,ve,ws) =
    Format.fprintf fmt "\\v%s%iu%i" s (int_of_velem ve) (int_of_ws ws)
  in

  let fmt_min_max fmt op sg k =
    match sg, k with
    | Signed, Op_w _ -> Format.fprintf fmt "s%s" op
    | Unsigned, Op_w _ -> Format.fprintf fmt "u%s" op
    | _ , Op_int -> Format.fprintf fmt "%s" op
  in

  match op with
  | Obeq   -> Format.fprintf fmt "="
  | Oand   -> Format.fprintf fmt "/\\"
  | Oor    -> Format.fprintf fmt "\\/"
  | Oadd _ -> Format.fprintf fmt "+"
  | Omul _ -> Format.fprintf fmt "*"
  | Odiv(sg, k) -> fmt_div fmt "div" "%/" "\\zquot" sg k
  | Omod(sg, k) -> fmt_div fmt "mod" "%%" "\\zrem"  sg k

  | Osub  _ -> Format.fprintf fmt "-"

  | Omin (sg, k) -> fmt_min_max fmt "min" sg k
  | Omax (sg, k) -> fmt_min_max fmt "max" sg k

  | Oland _ -> Format.fprintf fmt "`&`"
  | Olor  _ -> Format.fprintf fmt "`|`"
  | Olxor _ -> Format.fprintf fmt "`^`"
  | Olsr  _ -> Format.fprintf fmt "`>>`"
  | Olsl  _ -> Format.fprintf fmt "`<<`"
  | Oasr  _ -> Format.fprintf fmt "`|>>`"
  | Orol _ -> Format.fprintf fmt "`|<<|`"
  | Oror _ -> Format.fprintf fmt "`|>>|`"

  | Oeq   _ -> Format.fprintf fmt "="
  | Oneq  _ -> Format.fprintf fmt "<>"
  | Olt s -> fmt_signed fmt "lt" "<" s
  | Ole s -> fmt_signed fmt "le" "<=" s
  | Ogt _ | Oge _ -> assert false (* removed by toec_norm_cond *)

  | Ovadd(ve,ws) -> fmt_vop2 fmt ("add", ve, ws)
  | Ovsub(ve,ws) -> fmt_vop2 fmt ("sub", ve, ws)
  | Ovmul(ve,ws) -> fmt_vop2 fmt ("mul", ve, ws)
  | Ovlsr(ve,ws) -> fmt_vop2 fmt ("shr", ve, ws)
  | Ovlsl(ve,ws) -> fmt_vop2 fmt ("shl", ve, ws)
  | Ovasr(ve,ws) -> fmt_vop2 fmt ("sar", ve, ws)
  | Owi2 _ -> assert false (* wint should have been removed by wint_int or wint_word *)

let fmt_access aa = if aa = Warray_.AAdirect then "_direct" else ""

(* ------------------------------------------------------------------- *)
(* Easycrypt AST pretty-printing *)

let pp_ec_ident fmt ident = Format.fprintf fmt "@[%a@]" (pp_list "." pp_string) ident

let rec pp_ec_ast_expr fmt e = match e with
    | Econst z ->
        if Z.leq Z.zero z then Format.fprintf fmt "%a" Z.pp_print z
        else Format.fprintf fmt "(%a)" Z.pp_print z
    | Ebool b -> pp_bool fmt b
    | Eident s -> pp_ec_ident fmt s
    | Eapp (f, ops) ->
            Format.fprintf fmt "@[(@,%a@,)@]"
            (Format.(pp_print_list ~pp_sep:(fun fmt () -> fprintf fmt "@ ")) pp_ec_ast_expr)
            (f::ops)
    | Efun1 (var, e) ->
            Format.fprintf fmt "@[(fun %s => %a)@]" var pp_ec_ast_expr e
    | Eop2 (op, e1, e2) -> pp_ec_op2 fmt (op, e1, e2)
    | Eop3 (op, e1, e2, e3) -> pp_ec_op3 fmt (op, e1, e2, e3)
    | Elist es -> Format.fprintf fmt "@[[%a]@]" (pp_list ";@ " pp_ec_ast_expr) es
    | Etuple es -> Format.fprintf fmt "@[(%a)@]" (pp_list ",@ " pp_ec_ast_expr) es

and pp_ec_op2 fmt (op2, e1, e2) =
    let f fmt = match op2 with
    | ArrayGet -> Format.fprintf fmt "@[%a.[%a]@]"
    | Plus -> Format.fprintf fmt "@[(%a +@ %a)@]"
    | Infix s -> (fun pp1 e1 -> Format.fprintf fmt "@[(%a %s@ %a)@]" pp1 e1 s)
    | Prefix s -> Format.fprintf fmt "@[(%s@ %a %a)@]" s
    in
    (f fmt) pp_ec_ast_expr e1 pp_ec_ast_expr e2

and pp_ec_op3 fmt (op, e1, e2, e3) =
    let f fmt = match op with
    | Ternary -> Format.fprintf fmt "@[(%a ? %a : %a)@]"
    | If -> Format.fprintf fmt "@[(if %a then %a else %a)@]"
    | InORange -> Format.fprintf fmt "@[(%a <= %a < %a)@]"
    in
    (f fmt) pp_ec_ast_expr e1 pp_ec_ast_expr e2 pp_ec_ast_expr e3

let pp_ec_lvalue fmt (lval: ec_lvalue) =
    match lval with
    | LvIdent ident -> pp_ec_ident fmt ident
    | LvArrItem (ident, e) -> pp_ec_op2 fmt (ArrayGet, Eident ident, e)

let pp_ec_lvalues fmt (lvalues: ec_lvalues) =
    match lvalues with
    | [] -> assert false
    | [lv] -> pp_ec_lvalue fmt lv
    | _ -> Format.fprintf fmt "@[(%a)@]" (pp_list ",@ " pp_ec_lvalue) lvalues

let rec pp_ec_ast_stmt fmt stmt =
    Format.fprintf fmt "@[<v>%a@]" (pp_list "@ " pp_ec_ast_instr) stmt

and pp_ec_ast_instr fmt instr =
    match instr with
    | ESasgn (lv, e) -> Format.fprintf fmt "@[%a <-@ %a;@]" pp_ec_lvalues lv pp_ec_ast_expr e
    | EScall (lvs, f, args) ->
            let pp_res fmt lvs =
                if lvs = [] then
                    Format.fprintf fmt ""
                else
                    Format.fprintf fmt "%a <%@ " pp_ec_lvalues lvs
            in
            Format.fprintf fmt "@[%a%a (%a);@]"
                pp_res lvs
                pp_ec_ast_expr (Eident f)
                (pp_list ",@ " pp_ec_ast_expr) args
    | ESsample (lv, e) -> Format.fprintf fmt "@[%a <$@ %a;@]" pp_ec_lvalues lv pp_ec_ast_expr e
    | ESif (e, c1, c2) ->
            Format.fprintf fmt "@[<v>if (%a) {@   %a@ } else {@   %a@ }@]"
            pp_ec_ast_expr e pp_ec_ast_stmt c1 pp_ec_ast_stmt c2
    | ESwhile (e, c) ->
            Format.fprintf fmt "@[<v>while (%a) {@   %a@ }@]"
            pp_ec_ast_expr e pp_ec_ast_stmt c
    | ESreturn e -> Format.fprintf fmt "@[return %a;@]" pp_ec_ast_expr e
    | EScomment s -> Format.fprintf fmt "@[(* %s *)@]" s

let pp_ec_vdecl fmt (x, ty) = Format.fprintf fmt "%s:%a" x pp_string ty

let pp_ec_fun_decl fmt fdecl =
    let pp_ec_rty fmt rtys =
        if rtys = [] then Format.fprintf fmt "unit"
        else Format.fprintf fmt "@[%a@]" (pp_list " *@ " pp_string) rtys
    in
    Format.fprintf fmt
        "@[proc %s (@[%a@]) : @[%a@]@]"
        fdecl.fname
        (pp_list ",@ " pp_ec_vdecl) fdecl.args
        pp_ec_rty fdecl.rtys

let pp_ec_fun fmt f =
    let pp_decl_s fmt v = Format.fprintf fmt "var %a;" pp_ec_vdecl v in
    Format.fprintf fmt
        "@[<v>@[%a = {@]@   @[<v>%a@ %a@]@ }@]"
        pp_ec_fun_decl f.decl
        (pp_list "@ " pp_decl_s) f.locals
        pp_ec_ast_stmt  f.stmt

let pp_ec_item fmt it =
  let pp_option pp fmt = function
    | Some x -> pp fmt x
    | None -> ()
  in
  let pp_list_paren sep pp fmt xs =
    if xs = [] then ()
    else pp_paren (pp_list sep pp) fmt xs
  in
  match it with
  | IrequireImport is ->
    Format.fprintf fmt "@[require import@ @[%a@].@]" (pp_list "@ " pp_string) is
  | Iimport is ->
    Format.fprintf fmt "@[import@ @[%a@].@]" (pp_list "@ " pp_string) is
  | IfromRequireImport (m, is) ->
    Format.fprintf fmt "@[from %s require import@ @[%a@].@]" m (pp_list "@ " pp_string) is
  | Iabbrev (a, e) ->
    Format.fprintf fmt "@[abbrev %s =@ @[%a@].@]" a pp_ec_ast_expr e
  | Iop (a, opts, e) ->
    let pp_opts fmt = function
      | "" -> ()
      | opts -> Format.fprintf fmt " [%s]" opts
    in
    Format.fprintf fmt "@[op%a %s =@ @[%a@].@]" pp_opts opts a pp_ec_ast_expr e
  | ImoduleType mt ->
    Format.fprintf fmt "@[<v>@[module type %s = {@]@   @[<v>%a@]@ }.@]"
      mt.name (pp_list "@ " pp_ec_fun_decl) mt.funs
  | ImoduleEq m ->
    let pp_fun_eq fmt fe = Format.fprintf fmt "proc %s = %s" fe.new_fun fe.old_fun in
    let pp_mod_eq fmt (ma_name, ma_func, funs) = 
      Format.fprintf fmt "@[<v>@[module %s_args : %s.%s_args = {@]@   @[<v>%a@]@ }@ @ " ma_name ma_name ma_func (pp_list "@ " pp_fun_eq) funs;
    in
    let pp_item_eq fmt ie = match ie with
      | IEfun f -> pp_ec_fun fmt f
      | IEmod (m, ma, funs) -> pp_mod_eq fmt (m, ma, funs)
    in
    let pp_mp fmt (m, mt) = Format.fprintf fmt "%s:%s" m mt in
    Format.fprintf fmt "@[<v>@[module %s@[%a@]%a = {@]@   @[<v>%a%a%a@]@ }.@]"
      m.name
      (pp_list_paren ",@ " pp_mp) m.params
      (pp_option (fun fmt s -> Format.fprintf fmt " : %s" s)) m.ty
      (pp_list "@ " (fun fmt (v, t) -> Format.fprintf fmt "@[var %s : %s@]" v t)) m.vars
      (fun fmt _ -> if m.vars = [] then (Format.fprintf fmt "") else (Format.fprintf fmt "@ ")) ()
      (pp_list "@ " pp_item_eq) m.funs
  | Imodule m ->
    let pp_mp fmt (m, mt) = Format.fprintf fmt "%s:%s" m mt in
    Format.fprintf fmt "@[<v>@[module %s@[%a@]%a = {@]@   @[<v>%a%a%a@]@ }.@]"
      m.name
      (pp_list_paren ",@ " pp_mp) m.params
      (pp_option (fun fmt s -> Format.fprintf fmt " : %s" s)) m.ty
      (pp_list "@ " (fun fmt (v, t) -> Format.fprintf fmt "@[var %s : %s@]" v t)) m.vars
      (fun fmt _ -> if m.vars = [] then (Format.fprintf fmt "") else (Format.fprintf fmt "@ ")) ()
      (pp_list "@ " pp_ec_fun) m.funs
  | Itheory (b,th) ->
    Format.fprintf fmt "@[%stheory %s.@]" (if b then "abstract " else "") th
  | EndTheory th ->
    Format.fprintf fmt "@[end %s.@]" th
    | IopA (op, mt) ->
    Format.fprintf fmt "@[op %s : %s.@]" op mt
  | Iclone (mold, mnew, args) ->
    if args = [] then 
      Format.fprintf fmt "@[theory %s = %s.@]" mnew mold
    else
      Format.fprintf fmt "@[clone %s as %s with %a.@]"
        mold mnew
        (pp_list ",@ " (fun fmt (s, e) -> Format.fprintf fmt "op %s <- %a" s pp_ec_ast_expr e)) args

let pp_ec_prog fmt (prog:ec_prog) = Format.fprintf fmt "@[<v>%a@]" (pp_list "@ @ " pp_ec_item) prog

(* ------------------------------------------------------------------- *)
(* Array theory cloning *)

(* For negative lengths, we need to import Int. We import it systematically. *)
let pp_import_Int fmt () =
  Format.fprintf fmt "require import Int.@ @ "

let fmt_array_decl fmt i =
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JArray.@ @ ";
  Format.fprintf fmt "clone export PolyArray as Array%a  with op size <- %i.@]@." pp_length i i

let fmt_warray_decl fmt i =
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JWord_array.@ @ ";
  Format.fprintf fmt "clone export WArray as WArray%a  with op size <- %i.@]@." pp_length i i

let fmt_op fmt (op_name, v) = Format.fprintf fmt "op %s <- %i" op_name v

let fmt_the fmt (th, v) = Format.fprintf fmt "theory %s <- %s" th v

let fmt_th fmt (th, v) = Format.fprintf fmt "theory %s <= %s" th v

let fmt_arraywords_decl fmt (aw: arraywords) =
  let arrayn = Format.asprintf "Array%a" pp_length aw.sizea in
  let warrayn = Format.asprintf "WArray%a" pp_length (aw.sizew*aw.sizea) in
  let fmt_insts fmt (aw: arraywords) =
    Format.fprintf fmt "%a,@ %a,@ %a,@ %a,@ %a"
    fmt_op ("sizeW", aw.sizew)
    fmt_op ("sizeA", aw.sizea)
    fmt_th ("Word", Format.sprintf "W%i" (8*aw.sizew))
    fmt_th ("ArrayN", arrayn)
    fmt_th ("WArrayN", warrayn)
  in
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JWord JWord_array.@ @ ";
  Format.fprintf fmt "require import %s %s.@ @ " arrayn warrayn;
  Format.fprintf fmt "clone export ArrayWords as %s  with @[%a@].@]@."
    (fmt_array_theory (ArrayWords aw))
    fmt_insts aw

let fmt_subarray_decl fmt (s: subarray) =
  let arrays = Format.asprintf "Array%a" pp_length s.sizes in
  let arrayb = Format.asprintf "Array%a" pp_length s.sizeb in
  let fmt_insts fmt (s: subarray) =
    Format.fprintf fmt "%a,@ %a,@ %a,@ %a"
    fmt_op ("sizeS", s.sizes)
    fmt_op ("sizeB", s.sizeb)
    fmt_th ("ArrayS", arrays)
    fmt_th ("ArrayB", arrayb)
  in
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JArray.@ @ ";
  Format.fprintf fmt "require import %s %s.@ @ " arrays arrayb;
  Format.fprintf fmt "clone export SubArray as %s  with @[%a@].@]@."
    (fmt_array_theory (SubArray s))
    fmt_insts s

let fmt_subarraydirect_decl fmt (s: subarraydirect) =
  let arrayws = fmt_array_theory (ArrayWords {sizew=s.sizew; sizea=s.sizes}) in
  let arraywb = fmt_array_theory (ArrayWords {sizew=s.sizew; sizea=s.sizeb}) in
  let fmt_insts fmt (s: subarraydirect) =
    Format.fprintf fmt "%a,@ %a,@ %a,@ %a,@ %a,@ %a"
    fmt_op ("sizeW", s.sizew)
    fmt_op ("sizeS", s.sizes)
    fmt_op ("sizeB", s.sizeb)
    fmt_the ("Word", Format.sprintf "W%i" (8*s.sizew))
    fmt_th ("ArrayWordsS", arrayws)
    fmt_th ("ArrayWordsB", arraywb)
  in
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JWord JWord_array.@ @ ";
  Format.fprintf fmt "require import %s %s.@ @ " arrayws arraywb;
  Format.fprintf fmt "clone export SubArrayDirect as %s  with @[%a@].@]@."
    (fmt_array_theory (SubArrayDirect s))
    fmt_insts s

let fmt_subarraycast_decl fmt (s: subarraycast) =
  let arrayws = fmt_array_theory (ArrayWords {sizew=s.sizews; sizea=s.sizes}) in
  let arraywb = fmt_array_theory (ArrayWords {sizew=s.sizewb; sizea=s.sizeb}) in
  let fmt_insts fmt (s: subarraycast) =
    Format.fprintf fmt "%a,@ %a,@ %a,@ %a,@ %a,@ %a,@ %a,@ %a"
    fmt_op ("sizeWS", s.sizews)
    fmt_op ("sizeWB", s.sizewb)
    fmt_op ("sizeS", s.sizes)
    fmt_op ("sizeB", s.sizeb)
    fmt_the ("WordS", Format.sprintf "W%i" (8*s.sizews))
    fmt_the ("WordB", Format.sprintf "W%i" (8*s.sizewb))
    fmt_th ("ArrayWordsS", arrayws)
    fmt_th ("ArrayWordsB", arraywb)
  in
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JWord JWord_array.@ @ ";
  Format.fprintf fmt "require import %s %s.@ @ " arrayws arraywb;
  Format.fprintf fmt "clone export SubArrayCast as %s  with @[%a@].@]@."
    (fmt_array_theory (SubArrayCast s))
    fmt_insts s

let fmt_arrayaccesscast_decl fmt (s: arrayaccesscast) =
  let arraywb = fmt_array_theory (ArrayWords {sizew=s.sizewb; sizea=s.sizeb}) in
  let fmt_insts fmt (s: arrayaccesscast) =
    Format.fprintf fmt "%a,@ %a,@ %a,@ %a,@ %a,@ %a"
    fmt_op ("sizeWS", s.sizews)
    fmt_op ("sizeWB", s.sizewb)
    fmt_op ("sizeB", s.sizeb)
    fmt_the ("WordS", Format.sprintf "W%i" (8*s.sizews))
    fmt_the ("WordB", Format.sprintf "W%i" (8*s.sizewb))
    fmt_th ("ArrayWordsB", arraywb)
  in
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JWord JWord_array.@ @ ";
  Format.fprintf fmt "require import %s.@ @ " arraywb;
  Format.fprintf fmt "clone export ArrayAccessCast as %s  with @[%a@].@]@."
    (fmt_array_theory (ArrayAccessCast s))
    fmt_insts s

let fmt_bytearray_decl fmt n =
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JByte_array.@ @ ";
  Format.fprintf fmt "clone include ByteArray with op size <= %i.@]@." n

let fmt_subbytearray_decl fmt (s:subarray) =
  let arrays = fmt_array_theory (ByteArray s.sizes) in
  let arrayb = fmt_array_theory (ByteArray s.sizeb) in
  let fmt_insts fmt =
    Format.fprintf fmt "%a,@ %a"
    fmt_th ("Asmall", arrays)
    fmt_th ("Abig", arrayb)
  in
  Format.fprintf fmt "@[<v>";
  pp_import_Int fmt ();
  Format.fprintf fmt "from Jasmin require import JByte_array.@ @ ";
  Format.fprintf fmt "require import %s %s.@ @ " arrays arrayb;
  Format.fprintf fmt "clone SubByteArray as %s  with @[%t@].@]@."
    (fmt_array_theory (SubByteArray s))
    fmt_insts

let save_array_theory ~prefix at =
  let fname = Format.sprintf "%s.ec" (fmt_array_theory at) in
  let path = Filename.concat prefix fname in
  let out = open_out path in
  let fmt = Format.formatter_of_out_channel out in
  match at with
    | Array n -> fmt_array_decl fmt n
    | WArray n -> fmt_warray_decl fmt n
    | ArrayWords aw -> fmt_arraywords_decl fmt aw
    | SubArray sa -> fmt_subarray_decl fmt sa
    | SubArrayDirect sad -> fmt_subarraydirect_decl fmt sad
    | SubArrayCast sac -> fmt_subarraycast_decl fmt sac
    | ArrayAccessCast asc -> fmt_arrayaccesscast_decl fmt asc
    | ByteArray n -> fmt_bytearray_decl fmt n
    | SubByteArray sa -> fmt_subbytearray_decl fmt sa
    ;
  close_out out

(* ------------------------------------------------------------------- *)
(* Easycrypt AST construction helpers *)

let ec_ident s = Eident [s]
let ec_aget a i = Eop2 (ArrayGet, a, i)
let ec_int x = Econst (Z.of_int x)

let ec_vars (env: Env.t) (x: var) = Env.get_varname env x
let ec_vari env (x:var) = Eident [ec_vars env x]

let glob_mem = ["Glob"; "mem"]
let glob_memi = Eident glob_mem

let ec_apps1 s e = Eapp (ec_ident s, [e])

let ec_zeroext_sz (szo, szi) e =
  let io, ii = int_of_ws szo, int_of_ws szi in
  if ii < io then ec_apps1 (Format.sprintf "zeroextu%i" io) e
  else if ii = io then e
  else (* io < ii *) ec_apps1 (Format.sprintf "truncateu%i" io) e

let ec_zeroext (t_o, t_i) e =
  if t_o = t_i then e else ec_zeroext_sz (ws_of_ty t_o, ws_of_ty t_i) e

let ec_Array env n = Env.add_Array env n; Format.asprintf "Array%a" pp_length n

let ec_WArray env n = Env.add_WArray env n; Format.asprintf "WArray%a" pp_length n

let ec_BArray env n = Env.add_BArray env n; Format.asprintf "BArray%a" pp_length n

let ec_SBArray env (s:subarray) =
  Env.add_SBArray env s;
  Format.asprintf "SBArray%a_%a" pp_length s.sizeb pp_length s.sizes

let toec_ty onarray env ty = match ty with
    | Bty Bool -> "bool"
    | Bty Int  -> "int"
    | Bty (U ws) -> Format.sprintf "%s.t" (fmt_Wsz ws)
    | Arr(ws,n) -> onarray env ws n

let onarray_ty_dfl env ws n =
  Format.sprintf "%s.t %s.t" (fmt_Wsz ws) (ec_Array env n)

let of_list_dfl env ws n =
  let witness = Format.asprintf "witness<:%s.t>" (fmt_Wsz ws) in
  Eapp (Eident [ec_Array env n; "of_list"], [ec_ident witness])

let randombytes_suffix_dfl ws n =
  if ws = U8 then
    (* in the U8 case, we just print the length for backward compatibility *)
    Format.asprintf "%a" pp_length n
  else
    Format.asprintf "%a%s" pp_length n (fmt_Wsz ws)

let leak_arr_dfl env ws n e =
  Eapp (ec_ident (Format.sprintf "Leak_arr%s" (fmt_Wsz ws)),
        [Eapp (Eident [ec_Array env n; "to_list"], [e])])

(* ------------------------------------------------------------------- *)
(* Extraction of array operations *)

module type EcArray = sig
  val ec_darray8: Env.t -> wsize -> int -> ec_expr
  val ec_cast_array: Env.t -> wsize * int -> wsize * int -> ec_expr -> ec_expr
  val toec_pget: Env.t -> Memory_model.aligned * Warray_.arr_access * wsize * var * ec_expr -> ec_expr
  val toec_psub: Env.t -> Warray_.arr_access * wsize * int * int ggvar * ec_expr -> ec_expr
  val toec_laset: Env.t -> Warray_.arr_access * wsize * var * ec_expr -> ec_expr -> ec_instr
  val toec_lasub: Env.t -> Warray_.arr_access * wsize * int * var L.located * ec_expr -> ec_expr -> ec_expr

  val onarray_ty: Env.t -> wsize -> int -> string
  val add_arr: Env.t -> wsize -> int -> unit
  val add_jarray: Env.t -> wsize -> int -> unit
  val of_list:  Env.t -> wsize -> int -> ec_expr
  val randombytes_suffix: wsize -> int -> string

  (* [leak_arr env ws n e] builds the EasyCrypt leak value for an array
     expression [e] of logical word-size [ws] and length [n], in this array
     model's own native representation (e.g. a list of logical-width words
     for Old/WArray, always a list of bytes for BArray). *)
  val leak_arr: Env.t -> wsize -> int -> ec_expr -> ec_expr
end


module EcArrayOld : EcArray = struct
  let ec_WArray_init env ws n =
        Eident [ec_WArray env (arr_size ws n); Format.sprintf "init%i" (int_of_ws ws)]

  let ec_WArray_initf env ws n f =
    let i = Env.create_name env "i" in
    Eapp (ec_WArray_init env ws n, [Efun1 (i, f i)])

  let ec_Array_init env len = Eident [ec_Array env len; "init"]

  let ec_initi env (x, n, ws) =
    let f i = ec_aget x (ec_ident i) in
    ec_WArray_initf env ws n f

  let ec_initi_var env (x, n, ws) = ec_initi env (ec_vari env x, n, ws)

  let ec_darray8 env ws n =
    let wa = ec_WArray env (arr_size ws n) in
    let geti = Format.sprintf "get%i" (int_of_ws ws) in
    let eto = Efun1 ("a", Eapp (Eident [ec_Array env n; "init"], [
      Efun1 ("i", Eapp (Eident [wa; geti], [ec_ident "a"; ec_ident "i"]))
      ])) in
    Eapp (
            ec_ident "dmap",
            [Eident [wa; "darray"]; eto]
          )

  let ec_cast_array env (ws, n) (wse, ne) e =
    let i = Env.create_name env "i" in
    let geti = ec_ident (Format.sprintf "get%i" (int_of_ws ws)) in
    let init_fun = Efun1 (i, Eapp (geti, [ec_initi env (e, ne, wse); ec_ident i])) in
    Eapp (ec_Array_init env n, [init_fun])

  let toec_pget env (_a, aa, ws, x, e) =
    let (xws, n) = array_kind x.v_ty in
    if ws = xws && aa = Warray_.AAscale then
       ec_aget (ec_vari env x) e
    else
      Eapp (
        (ec_ident (Format.sprintf "get%i%s" (int_of_ws ws) (fmt_access aa))),
        [ec_initi_var env (x, n, xws); e]
       )

  let toec_psub env (aa, ws, len, x, e) =
    assert (check_array env x.gv);
    let i = Env.create_name env "i" in
    let x = L.unloc x.gv in
    let (xws,n) = array_kind x.v_ty in
    if ws = xws && aa = Warray_.AAscale then
        Eapp (
            ec_Array_init env len,
            [
                Efun1 (i, ec_aget (ec_vari env x)  (Eop2 (Plus, e, ec_ident i)))
        ])
    else
        Eapp (
            ec_Array_init env len,
            [
                Efun1 (i,
                Eapp (ec_ident (Format.sprintf "get%i%s" (int_of_ws ws) (fmt_access aa)), [
                    ec_initi_var env (x, n, xws); Eop2 (Plus, e, ec_ident i)
            ])
                )
        ])

  let toec_laset env (aa, ws, x, e1) e =
    let (xws,n) = array_kind x.v_ty in
    if ws = xws && aa = Warray_.AAscale then
      ESasgn ([LvArrItem ([ec_vars env x], e1)], e)
    else
      let eset =
        let nws = n * int_of_ws xws in
        let warray = ec_WArray env (nws / 8) in
        let waget = Eident [warray; Format.sprintf "get%i" (int_of_ws xws)] in
        let wsi = int_of_ws ws in
        let waset = Eident [warray; Format.sprintf "set%i%s" wsi (fmt_access aa)] in
        let updwa = Eapp (waset, [ec_initi_var env (x, n, xws); e1; e]) in
        Eapp (ec_Array_init env n, [Eapp (waget, [updwa])]) in
      ESasgn ([LvIdent [ec_vars env x]], eset)

  let toec_lasub env (aa, ws, len, x, e1) e =
    assert (check_array env x);
    let x = L.unloc x in
    let (xws, n) = array_kind x.v_ty in
    if ws = xws && aa = Warray_.AAscale then
        let i = Env.create_name env "i" in
        let range_ub = Eop2 (Plus, e1, ec_int len) in
        Eapp (ec_Array_init env n, [
            Efun1 (i, Eop3 (
                If,
                Eop3 (InORange, e1, ec_ident i, range_ub),
                ec_aget e (Eop2 (Infix "-", ec_ident i, e1)),
                ec_aget (ec_vari env x) (ec_ident i)
                ))
        ])
    else
      let nws = n * int_of_ws xws in
      let nws8 = nws / 8 in
      let start =
        if aa = Warray_.AAscale then
          Eop2 (Infix "*", ec_int (int_of_ws ws / 8), e1)
        else
          e1
      in
      let len8 = len * int_of_ws ws / 8 in
      let i = Env.create_name env "i" in
      let in_range = Eop3 (InORange, start, ec_ident i, Eop2 (Plus, start, ec_int len8)) in
      let ainit = Eident [ec_WArray env nws8; "init8"] in
      let aw_get8 len = Eident [ec_WArray env len; "get8"] in
      let at = Eapp (aw_get8 len8, [ec_initi env (e, len, ws); Eop2 (Infix "-", ec_ident i, start)]) in
      let ae = Eapp (aw_get8 nws8, [ec_initi_var env (x, n, xws); ec_ident i]) in
      let a = Eapp (ainit, [Efun1 (i, Eop3 (If, in_range, at, ae))]) in
      let wag = Eident [ec_WArray env nws8; Format.sprintf "get%i" (int_of_ws xws)] in
      Eapp (ec_Array_init env n, [Eapp (wag, [a])])

  let onarray_ty = onarray_ty_dfl

  let add_arr env _ws n = Env.add_Array env n
  let add_jarray env ws n = Env.add_jarray env ws n

  let of_list =  of_list_dfl

  let randombytes_suffix = randombytes_suffix_dfl

  let leak_arr = leak_arr_dfl
end

module EcWArray: EcArray = struct
  let ec_darray8 env ws n =
    Env.add_ArrayWords env (ws2bytes ws) n;
    let aw = fmt_array_theory (ArrayWords { sizew=ws2bytes ws; sizea=n }) in
    let eto = Eident [aw; "to_word_array"] in
    Eapp (
            ec_ident "dmap",
            [Eident [ec_WArray env (arr_size ws n); "darray"]; eto]
          )

  let ec_cast_array env (ws, n) (wse, ne) e =
    let sizews = ws2bytes ws in
    let sizewb = ws2bytes wse in
    Env.add_SubArrayCast env sizews sizewb n ne;
    let sa = fmt_array_theory (SubArrayCast { sizews; sizewb; sizes = n; sizeb = ne }) in
    Eapp (Eident [sa; "get_sub"], [e; ec_int 0])

  let toec_pget env (_a, aa, ws, x, e) =
    let (xws,n) = array_kind x.v_ty in
    if ws = xws && aa = Warray_.AAscale then
       ec_aget (ec_vari env x) e
    else
      let sizews = ws2bytes ws in
      let sizewb = ws2bytes xws in
      Env.add_ArrayAccessCast env sizews sizewb n;
      let arrayaccesscast = fmt_array_theory (ArrayAccessCast { sizews; sizewb; sizeb = n }) in
      let getf = Format.sprintf "get_cast%s" (fmt_access aa) in
      Eapp (Eident [arrayaccesscast; getf], [ec_vari env x; e])

  let toec_psub env (aa, ws, len, x, e) =
    assert (check_array env x.gv);
    let x = L.unloc x.gv in
    let (xws,n) = array_kind x.v_ty in
    let subf =
      if ws = xws then
        if aa = Warray_.AAscale then begin
          (* Sub-array access aligned *)
          Env.add_SubArray env len n;
          let subarray = fmt_array_theory (SubArray { sizes = len; sizeb = n }) in
          Eident [subarray; "get_sub"]
        end else begin
          (* Sub-array access unaligned *)
          let sizew = ws2bytes ws in
          Env.add_SubArrayDirect env sizew len n;
          let sa = fmt_array_theory (SubArrayDirect { sizew; sizes = len; sizeb = n }) in
          Eident [sa; "get_sub_direct"]
        end
      else begin
        (* Sub-array access typecast (direct or not) *)
        let get_sub = if aa = Warray_.AAscale then "get_sub" else "get_sub_direct" in
        let sizews = ws2bytes ws in
        let sizewb = ws2bytes xws in
        Env.add_SubArrayCast env sizews sizewb len n;
        let sa = fmt_array_theory (SubArrayCast { sizews; sizewb; sizes = len; sizeb = n }) in
        Eident [sa; get_sub]
      end
    in
    Eapp (subf, [ec_vari env x; e])

  let toec_laset env (aa, ws, x, e1) e =
    let (xws,n) = array_kind x.v_ty in
    if ws = xws && aa = Warray_.AAscale then
      ESasgn ([LvArrItem ([ec_vars env x], e1)], e)
    else
      let eset =
        let sizews = ws2bytes ws in
        let sizewb = ws2bytes xws in
        Env.add_ArrayAccessCast env sizews sizewb n;
        let arrayaccesscast = fmt_array_theory (ArrayAccessCast { sizews; sizewb; sizeb = n }) in
        let setf = Format.sprintf "set_cast%s" (fmt_access aa) in
        let subf = Eident [arrayaccesscast; setf] in
        Eapp (subf, [ec_vari env x; e1; e]) in
      ESasgn ([LvIdent [ec_vars env x]], eset)

  let toec_lasub env (aa, ws, len, x, e1) e =
    assert (check_array env x);
    let x = L.unloc x in
    let (xws, n) = array_kind x.v_ty in
    let subf =
      if ws = xws then
        if aa = Warray_.AAscale then begin
          (* Sub-array update aligned *)
          Env.add_SubArray env len n;
          let subarray = fmt_array_theory (SubArray { sizes = len; sizeb = n }) in
          Eident [subarray; "set_sub"]
        end else begin
          (* Sub-array update unaligned *)
          let sizew = ws2bytes ws in
          Env.add_SubArrayDirect env sizew len n;
          let sa = fmt_array_theory (SubArrayDirect { sizew; sizes = len; sizeb = n }) in
          Eident [sa; "set_sub_direct"]
        end
      else begin
        (* Sub-array update typecast (direct or not) *)
        let set_sub = if aa = Warray_.AAscale then "set_sub" else "set_sub_direct" in
        let sizews = ws2bytes ws in
        let sizewb = ws2bytes xws in
        Env.add_SubArrayCast env sizews sizewb len n;
        let sa = fmt_array_theory (SubArrayCast { sizews; sizewb; sizes = len; sizeb = n }) in
        Eident [sa; set_sub]
      end
    in
    Eapp (subf, [ec_vari env x; e1; e])

  let onarray_ty = onarray_ty_dfl

  let add_arr env _ws n = Env.add_Array env n

  let add_jarray env ws n = Env.add_jarray env ws n

  let of_list =  of_list_dfl

  let randombytes_suffix = randombytes_suffix_dfl

  let leak_arr = leak_arr_dfl
end

module EcBArray : EcArray = struct
  let ec_darray8 (env: Env.t) ws (n:int) =
    Eident [ec_BArray env (arr_size ws n); "darray"]

  let ec_cast_array (_env:Env.t) (ws1, sz1) (ws2, sz2) e =
    assert (Prog.arr_size ws1 sz1 = Prog.arr_size ws2 sz2);
    e

  let direct aa =
    match aa with
    | Warray_.AAdirect -> "d"
    | Warray_.AAscale -> ""

  let scale aa ws =
    match aa with
    | Warray_.AAdirect -> ""
    | Warray_.AAscale -> Format.sprintf "%i" (int_of_ws ws)

  let toec_pget (env:Env.t) (_a, aa, ws, x, ei) =
    let (xws, n) = array_kind x.v_ty in
    let sz = arr_size xws n in
    Eapp (Eident [ec_BArray env sz; Format.sprintf "get%i%s" (int_of_ws ws) (direct aa)],
          [ec_vari env x; ei])

  let toec_laset (env:Env.t) (aa, ws, x, ei) e =
    let (xws,n) = array_kind x.v_ty in
    let sz = arr_size xws n in
    let eset =
      Eapp (Eident [ec_BArray env sz; Format.sprintf "set%i%s" (int_of_ws ws) (direct aa)],
            [ec_vari env x; ei; e]) in
    ESasgn ([LvIdent [ec_vars env x]], eset)

  let toec_psub (env:Env.t) (aa, ws, len, x, ei) =
    let x = L.unloc x.gv in
    let (xws,n) = array_kind x.v_ty in
    let sizes = arr_size ws len in
    let sizeb = arr_size xws n in
    let s = { sizes; sizeb } in
    Eapp(Eident [ec_SBArray env s; Format.sprintf "get_sub%s" (scale aa ws)],
         [ec_vari env x; ei])

  let toec_lasub (env:Env.t) (aa, ws, len, x, ei) e =
    let x = L.unloc x in
    let (xws,n) = array_kind x.v_ty in
    let sizes = arr_size ws len in
    let sizeb = arr_size xws n in
    let s = { sizes; sizeb } in
    Eapp(Eident [ec_SBArray env s; Format.sprintf "set_sub%s" (scale aa ws)],
         [ec_vari env x; ei; e])

  let onarray_ty env ws n =
    Format.sprintf "%s.t" (ec_BArray env (arr_size ws n))

  let add_arr env ws n = Env.add_BArray env (arr_size ws n)

  let add_jarray = add_arr

  let of_list env ws n =
    Eident [ec_BArray env (arr_size ws n); Format.sprintf "of_list%i" (int_of_ws ws)]

  let randombytes_suffix ws n =
    Format.asprintf "%i" (arr_size ws n)

  let leak_arr env ws n e =
    Eapp (ec_ident "Leak_arrW8",
          [Eapp (Eident [ec_BArray env (arr_size ws n); "to_list"], [e])])
end

(* ------------------------------------------------------------------- *)
(* Jasmin AST transformation and helpers *)

let base_op = function
  | Sopn.Oasm (Arch_extra.BaseOp (_, o)) -> Sopn.Oasm (Arch_extra.BaseOp(None,o))
  | o -> o

let ty_expr = function
  | Pconst _       -> tint
  | Pbool _        -> tbool
  | Parr_init (ws, len) -> Arr (ws, len)
  | Pvar x         -> x.gv.L.pl_desc.v_ty
  | Pload (_, sz,_) -> tu sz
  | Pget  (_,_, sz,_,_) -> tu sz
  | Psub (_,ws, len, _, _) -> Arr(ws, len)
  | Papp1 (op,_)   -> Conv.ty_of_cty (snd (Operators.type_of_op1 op))
  | Papp2 (op,_,_) -> Conv.ty_of_cty (snd (Operators.type_of_op2 op))
  | PappN (op, _)  -> Conv.ty_of_cty (snd (Operators.type_of_opN op))
  | Pif (ty,_,_,_) -> ty

let ty_sopn pd msfsz asmOp op es =
  match op with
  (* Do a special case for copy since the Coq type loose information  *)
  | Sopn.Opseudo_op (Pseudo_operator.Ocopy(ws, n)) ->
    let l = [Arr(ws, Conv.int_of_cz n)] in
    l, l
  | Sopn.Opseudo_op (Pseudo_operator.Oswap _) ->
    let l = List.map ty_expr es in
    l, l
  | _ ->
    List.map Conv.ty_of_cty (Sopn.sopn_tout pd msfsz asmOp op),
    List.map Conv.ty_of_cty (Sopn.sopn_tin pd msfsz asmOp op)

let ty_lval = function
  | Lnone (_, ty) -> ty
  | Lvar x -> (L.unloc x).v_ty
  | Lmem (_, ws,_,_) | Laset(_, _, ws, _, _) -> Bty (U ws)
  | Lasub (_,ws, len, _, _) -> Arr(ws, len)

module type EcExpression = sig
  val ec_cast: Env.t -> ty * ty -> ec_expr -> ec_expr
  val toec_cast: Env.t -> ty * expr -> ec_expr
  val toec_expr: Env.t -> expr -> ec_expr
end

let int_of_word ws e = Papp1 (Oint_of_word(Unsigned, ws), e)

let int_of_ptr pd e =
   match e with
   | Papp1(Owi1(_, WIwint_of_int ws), e) when ws = pd -> e
   | _ -> int_of_word pd e

(* ------------------------------------------------------------------- *)
(* Jasmin AST -> Easycrypt AST *)
module EcExpression(EA: EcArray): EcExpression = struct
  (* ------------------------------------------------------------------- *)
  (* Extraction of expressions *)

  (* The word truncations are explicit in the program (pass toec_cast); only
     the array casts remain, as their encoding depends on the array model. *)
  let ec_cast env (ty, ety) e =
      if ety = ty then e
      else
          match ty with
          | Bty _ -> e
          | Arr(ws, n) ->
              let wse, ne = array_kind ety in
              EA.ec_cast_array env (ws, n) (wse, ne) e

  let rec ec_op1 op e = match op with
    | Oword_of_int sz ->
      ec_apps1 (Format.sprintf "%s.of_int" (fmt_Wsz sz)) e
    | Oint_of_word(s, sz) ->
      ec_apps1 (Format.sprintf "%s.to_%sint" (fmt_Wsz sz) (string_of_signess s)) e
    | Osignext(szo,_szi) ->
      ec_apps1 (Format.sprintf "sigextu%i" (int_of_ws szo)) e
    | Ozeroext(szo,szi) -> ec_zeroext_sz (szo, szi) e
    | Onot     -> ec_apps1 "!" e
    | Olnot _  -> ec_apps1 "invw" e
    | Oneg _   -> ec_apps1 "-" e
    | Owi1 (_, WIwint_of_int sz) -> ec_op1 (Oword_of_int sz) e
    | Owi1 _ -> assert false (* other wint operator should have been removed by wint_int or wint_word *)

  let rec toec_expr env (e: expr) =
      match e with
      | Pconst z -> Econst z
      | Pbool b -> Ebool b
      | Parr_init (_ws, _n) -> ec_ident "witness"
      | Pvar x -> ec_vari env (L.unloc x.gv)
      | Pget (a, aa, ws, y, e) ->
          EA.toec_pget env (a, aa, ws, L.unloc y.gv, toec_expr env e)
      | Psub (aa, ws, len, x, e) -> EA.toec_psub env (aa, ws, len, x, toec_expr env e)
      | Pload (_, sz, e) ->
          let load = ec_ident (Format.sprintf "loadW%i" (int_of_ws sz)) in
          Eapp (load, [
              glob_memi; toec_expr env (int_of_ptr (Env.pd env) e)
          ])
      | Papp1 (op1, e) ->
            ec_op1 op1 (toec_cast env (Conv.ty_of_cty (fst (Operators.type_of_op1 op1)), e))
      | Papp2 (Omax _ |Omin _  as op2, e1, e2) ->
          let t1, t2 = fst (Operators.type_of_op2 op2) in
          let te1 = (Conv.ty_of_cty t1, e1) in
          let te2 = (Conv.ty_of_cty t2, e2) in
          let op = Prefix (Format.asprintf "%a" fmt_op2 op2) in
          Eop2 (op, toec_cast env te1, toec_cast env te2)
      | Papp2 (op2, e1, e2) ->
          let t1, t2 = fst (Operators.type_of_op2 op2) in
          let te1 = (Conv.ty_of_cty t1, e1) in
          let te2 = (Conv.ty_of_cty t2, e2) in
          let op = Infix (Format.asprintf "%a" fmt_op2 op2) in
          Eop2 (op, (toec_cast env te1), (toec_cast env te2))
      | PappN (op, es) ->
          begin match op with
          | Opack (ws, we) ->
              let i = int_of_pe we in
              let rec aux es =
                  match es with
                  | [] -> assert false
                  | [e] -> toec_expr env e
                  | e::es ->
                          let exp2i = Eop2 (Infix "^", Econst (Z.of_int 2), Econst (Z.of_int i)) in
                          Eop2 (
                              Infix "+",
                              Eop2 (Infix "%%", toec_expr env e, exp2i),
                              Eop2 (Infix "*", exp2i, aux es)
                              )
              in
              ec_apps1 (Format.sprintf "W%i.of_int" (int_of_ws ws)) (aux (List.rev es))
          | Ocombine_flags c ->
              Eapp (
                  ec_ident (Printer.string_of_combine_flags c),
                  List.map (toec_expr env) es
              )
          | Oarray len ->
              Eapp (
                  EA.of_list env U8 (Conv.int_of_cz len),
                  [Elist (List.map (toec_expr env) es)]
              )
          end
      | Pif(_,e1,et,ef) ->
          let ty = ty_expr e in
          Eop3 (
              Ternary,
              toec_expr env e1,
              toec_cast env (ty, et),
              toec_cast env (ty, ef)
          )

  and toec_cast env (ty, e) = ec_cast env (ty, ty_expr e) (toec_expr env e)
end

module type EcLeakage = sig
  val ec_leaks_es: Env.t -> exprs -> ec_stmt
  val ec_leaks_opn: Env.t -> exprs -> ec_stmt
  val ec_leaking_if: Env.t -> expr -> (Env.t -> ec_stmt) -> (Env.t -> ec_stmt) -> ec_stmt
  val ec_leaking_while: Env.t -> expr -> (Env.t -> ec_stmt) -> ec_stmt
  val ec_leaks_lvs: Env.t -> lvals -> ec_stmt
  val global_leakage_vars: Env.t -> (ec_modty * ec_modty) list
  val leakage_imports: Env.t -> ec_item list
  (* The next five hooks take the name of the function that is defined or
     called. *)
  val ec_fun_leak_init: Env.t -> funname -> ec_stmt
  val ec_leak_ret: Env.t -> funname -> ec_expr list -> ec_expr list
  val ec_leak_rty: Env.t -> funname -> ec_ty list -> ec_ty list
  val ec_leak_call_lvs: Env.t -> funname -> ec_lvalues
  val ec_leak_call_acc: Env.t -> funname -> ec_stmt
  val ec_leak_declassify: Env.t -> expr -> ec_stmt
  val ec_leak_declassify_mem: Env.t -> BinNums.coq_Z -> expr -> ec_stmt
end

module EcLeakNormal(EE: EcExpression): EcLeakage = struct
  let ec_leaks_es _env _es = []
  let ec_leaks_opn _env _es = []
  let ec_leaking_if env e c1 c2 = [ESif (EE.toec_expr env e, c1 env, c2 env)]
  let ec_leaking_while env e c =
    [ESwhile (EE.toec_expr env e, c env)]
  let ec_leaks_lvs _env _lvs = []
  let global_leakage_vars _env = []
  let leakage_imports _env = []
  let ec_fun_leak_init _env _f = []
  let ec_leak_ret _env _f ret = ret
  let ec_leak_rty _env _f rtys = rtys
  let ec_leak_call_lvs _env _f = []
  let ec_leak_call_acc _env _f = []
  let ec_leak_declassify _env _e = []
  let ec_leak_declassify_mem _env _len _e = []
end

module EcLeakConstantTimeGlobal(EE: EcExpression): EcLeakage = struct
  open EE

  let rec leaks_e_rec pd leaks e =
    match e with
    | Pconst _ | Pbool _ | Parr_init _ |Pvar _ -> leaks
    | Pload (_,_,e) -> leaks_e_rec pd (int_of_ptr pd e :: leaks) e
    | Pget (_,_,_,_, e) | Psub (_,_,_,_,e) -> leaks_e_rec pd (e::leaks) e
    | Papp1 (_, e) -> leaks_e_rec pd leaks e
    | Papp2 (_, e1, e2) -> leaks_e_rec pd (leaks_e_rec pd leaks e1) e2
    | PappN (_, es) -> leaks_es_rec pd leaks es
    | Pif  (_, e1, e2, e3) -> leaks_e_rec pd (leaks_e_rec pd (leaks_e_rec pd leaks e1) e2) e3
  and leaks_es_rec pd leaks es = List.fold_left (leaks_e_rec pd) leaks es

  let leaks_e pd e = leaks_e_rec pd [] e
  let leaks_es pd es = leaks_es_rec pd [] es

  let ece_leaks_e env e = List.map (toec_expr env) (leaks_e (Env.pd env) e)

  let ec_newleaks leaks =
      let add_leak lacc l = Eop2 (Infix "::", l, lacc) in
      List.fold_left add_leak (ec_ident "leakages") leaks

  let ec_addleaks leaks = [ESasgn ([LvIdent ["leakages"]], ec_newleaks leaks)]

  let ec_leaks = function
    | [] -> []
    | es -> ec_addleaks [Eapp (ec_ident "LeakAddr", [Elist es])]

  let ec_leaks_es env es = ec_leaks (List.map (toec_expr env) (leaks_es (Env.pd env) es))

  let ec_leaks_opn env es =  ec_leaks_es env es

  let leak_cond env e = ec_addleaks [
    Eapp (ec_ident "LeakAddr", [Elist (ece_leaks_e env e)]);
    Eapp (ec_ident "LeakCond", [toec_expr env e])
  ]

  let ec_leaking_if env e c1 c2 =
    leak_cond env e @ [ESif (EE.toec_expr env e, c1 env, c2 env)]

  let ec_leaking_while env e c =
    let le = leak_cond env e in
    le @ [ESwhile (EE.toec_expr env e, (c env @ le))]

  let leaks_lval pd = function
    | Lnone _ | Lvar _ -> []
    | Laset (_,_,_,_, e) | Lasub (_,_,_,_,e) -> leaks_e_rec pd [e] e
    | Lmem (_, _, _,e) -> leaks_e_rec pd [int_of_ptr pd e] e

  let ec_leaks_lv env lv = ec_leaks (List.map (toec_expr env) (leaks_lval (Env.pd env) lv))

  let ec_leaks_lvs env lvs = List.concat_map (ec_leaks_lv env) lvs

  let global_leakage_vars _env = [("leakages", "leakages_glob_t")]

  let leakage_imports _env = [IfromRequireImport ("Jasmin", ["JLeakage"])]

  let ec_fun_leak_init _env _f = []

  let ec_leak_ret _env _f ret = ret

  let ec_leak_rty _env _f rtys = rtys

  let ec_leak_call_lvs _env _f = []

  let ec_leak_call_acc _env _f = []

  let ec_leak_declassify _env _e = []

  let ec_leak_declassify_mem _env _len _e = []
end

(* [LeakValue] computes the EasyCrypt expression that represents the full
   leakage of a Jasmin value, used both by [EcLeakConstantTime]'s
   condition leaks and by [EcLeakDeclassify]'s
   [ec_leak_declassify]/[ec_leak_declassify_mem]. *)
module LeakValue (EA: EcArray) (EE: EcExpression) = struct
  open EE

  let leak_addr env e = Eapp (ec_ident "Leak_int", [toec_expr env e])

  let leak_addr_mem env e =
    leak_addr env (int_of_ptr (Env.pd env) e)

  let leak_val env e =
    match ty_expr e with
    | Bty Bool   -> [Eapp (ec_ident "Leak_bool", [toec_expr env e])]
    | Bty Int    -> [Eapp (ec_ident "Leak_int", [toec_expr env e])]
    | Bty (U ws) -> [Eapp (ec_ident (Format.sprintf "Leak_%s" (fmt_Wsz ws)), [toec_expr env e])]
    | Arr (ws, n) -> [EA.leak_arr env ws n (toec_expr env e)]

  (* Leak the [len] bytes of memory starting at address [e], as introduced
     by [Odeclassify_mem] (the form [#declassify] of a reg-ptr array takes
     once stack allocation has turned it into a plain memory region). *)
  let leak_mem env len e =
    let addr = toec_expr env (int_of_ptr (Env.pd env) e) in
    let i = Env.create_name env "i" in
    [Eapp (ec_ident "Leak_arrW8", [
      Eapp (ec_ident "mkseq", [
        Efun1 (i, Eapp (ec_ident "loadW8", [glob_memi; Eop2 (Plus, addr, ec_ident i)]));
        ec_int (Conv.int_of_cz len)
      ])
    ])]
end

(* Bits of leakage threading shared between the CT and Declassify modes:
   the per-function local accumulator variable itself, and the plumbing
   that turns it into an extended function signature. *)
module EcLeakAccCommon (EE: EcExpression) = struct
  let asgn s e = ESasgn ([LvIdent [s]], e)

  let reset_leak vleak = [asgn vleak (Elist [])]

  let leakv_ty = "JLeakage.leakages"
  let leakacc_prefix = "leak"

  let start_leakacc env = reset_leak (Env.create_aux env leakacc_prefix leakv_ty)

  let leakacc env = Env.reuse_aux env leakacc_prefix leakv_ty

  (* Append the (list-valued) EasyCrypt expression [leaks_e] to [leakv]. *)
  let append_leaks leakv leaks_e =
    [asgn leakv (Eop2 (Infix "++", Eident [leakv], leaks_e))]

  (* Append a single leakage node to [leakv]. *)
  let push_leak leakv leak = append_leaks leakv (Elist [leak])

  let global_leakage_vars _env = []

  let leakage_imports _env = [IfromRequireImport ("Jasmin", ["JLeakage"])]

  let ec_fun_leak_init env _f = start_leakacc env

  let ec_leak_declassify _env _e = []

  let ec_leak_declassify_mem _env _len _e = []
end

(* 'Cryptographic constant-time' leaks: memory/array access addresses, and
   the values of branch conditions, threaded through a per-function accumulator
   that is nested per control-flow block (an if/while's own leaks are grouped
   into one [LeakList] node). See [EcLeakDeclassify] for the flat alternative. *)
module EcLeakConstantTime (EA: EcArray) (EE: EcExpression): EcLeakage = struct
  include EcLeakAccCommon (EE)
  open EE
  module LV = LeakValue(EA)(EE)
  open LV

  let rec leaks_e_rec env leaks = function
    | Pconst _ | Pbool _ | Parr_init _ | Pvar _ -> leaks
    | Pload (_,_,e) -> leaks_e_rec env (leak_addr_mem env e :: leaks) e
    | Pget (_,_,_,_, e) | Psub (_,_,_,_,e) -> leaks_e_rec env (leak_addr env e :: leaks) e
    | Papp1 (_, e) -> leaks_e_rec env leaks e
    | Papp2 (_, e1, e2) -> leaks_es_rec env leaks [e1; e2]
    | PappN (_, es) -> leaks_es_rec env leaks es
    | Pif  (_, e1, e2, e3) -> leaks_es_rec env leaks [e1; e2; e3]

  and leaks_es_rec env leaks es = List.fold_left (leaks_e_rec env) leaks es

  let leaks_es env es = leaks_es_rec env [] es

  let leaks_lval env = function
    | Lnone _ | Lvar _ -> []
    | Laset (_,_,_,_, e) | Lasub (_,_,_,_,e) -> leaks_e_rec env [leak_addr env e] e
    | Lmem (_, _, _,e) -> leaks_e_rec env [leak_addr_mem env e] e

  let leak_cond env e = leaks_es env [e] @ leak_val env e

  let leaklist leaks = Eapp (Eident ["LeakList"], [Elist leaks])

  let leaklistv leakv = Eapp (Eident ["LeakList"], [Eident [leakv]])

  let leak_block env c acc =
    let env_block = Env.new_aux_range env in
    let leak_reset = start_leakacc env_block in
    leak_reset @ (c env_block) @ (push_leak acc (leaklistv (leakacc env_block)))

  let ec_addleaks env leaks = match leaks with
    | [] -> []
    | _ -> push_leak (leakacc env) (leaklist leaks)

  let ec_leaks_es env es = ec_addleaks env (leaks_es env es)

  let ec_leaks_lv env lv = ec_addleaks env (leaks_lval env lv)

  let ec_leaks_lvs env lvs = List.concat_map (ec_leaks_lv env) lvs

  let ec_leaks_opn env es = ec_addleaks env (leaks_es env es)

  let ec_leaking_if env e c1 c2 =
    let acc = leakacc env in
    ec_addleaks env (leak_cond env e) @
    [ESif (toec_expr env e, leak_block env c1 acc, leak_block env c2 acc)]

  let ec_leaking_while env e c =
    let env = Env.new_aux_range env in
    let vleak_cond = Env.create_aux env "leak_cond" leakv_ty in
    let leak_c = Env.create_aux env "_b" leakv_ty in
    let leaking_c = leak_block env c leak_c in
    let reset_c_leak = reset_leak leak_c in
    reset_leak vleak_cond @ reset_c_leak @
    push_leak vleak_cond (leaklist (leak_cond env e)) @
    [ESwhile (
      toec_expr env e,
      leaking_c @ push_leak vleak_cond (leaklist (leak_cond env e))
    )] @
    push_leak (leakacc env) (leaklist ([leaklistv vleak_cond; leaklistv leak_c]))

  let ec_leak_ret env _f ret =
    (env |> leakacc |> leaklistv) :: ret

  let leak_ret_ty = "JLeakage.leakage"
  let leak_ret_prefix = "leak_c"

  let ec_leak_rty _env _f rtys = leak_ret_ty :: rtys

  let ec_leak_call_lvs env _f = [LvIdent [Env.create_aux env leak_ret_prefix leak_ret_ty]]

  let ec_leak_call_acc env _f =
    push_leak (leakacc env) (ec_ident (Env.reuse_aux env leak_ret_prefix leak_ret_ty))
end

(* Only leaks explicitly-declassified values.
   Values are accumulated in a flat list. Only the functions of [D.leaking],
   those that declassify a value, return a leakage. *)
module EcLeakDeclassify (EA: EcArray) (EE: EcExpression) (D: sig val leaking: Sf.t end): EcLeakage = struct
  include EcLeakAccCommon (EE)
  open EE
  module LV = LeakValue(EA)(EE)

  let leaks f = Sf.mem f D.leaking

  let ec_fun_leak_init env f = if leaks f then ec_fun_leak_init env f else []

  let ec_leaks_es _env _es = []
  let ec_leaks_lvs _env _lvs = []
  let ec_leaks_opn _env _es = []

  let ec_leaking_if env e c1 c2 = [ESif (toec_expr env e, c1 env, c2 env)]
  let ec_leaking_while env e c = [ESwhile (toec_expr env e, c env)]

  let ec_leak_ret env f ret = if leaks f then ec_ident (leakacc env) :: ret else ret

  let ec_leak_rty _env f rtys = if leaks f then leakv_ty :: rtys else rtys

  let leak_ret_prefix = "leak_c"

  let ec_leak_call_lvs env f =
    if leaks f then [LvIdent [Env.create_aux env leak_ret_prefix leakv_ty]] else []

  let ec_leak_call_acc env f =
    if leaks f then
      append_leaks (leakacc env) (ec_ident (Env.reuse_aux env leak_ret_prefix leakv_ty))
    else []

  let ec_leak_declassify env e = append_leaks (leakacc env) (Elist (LV.leak_val env e))

  let ec_leak_declassify_mem env len e = append_leaks (leakacc env) (Elist (LV.leak_mem env len e))
end

module Extraction
  (EA: EcArray)
  (EL: EcLeakage) =
struct
  open EcExpression(EA)
  open EL
  (* ------------------------------------------------------------------- *)
  (* Extraction of lvals *)

  let toec_lval1 env lv e =
      match lv with
      | Lnone _ -> assert false
      | Lmem(_, ws, _, e1) ->
        let storewi = ec_ident (Format.sprintf "storeW%i" (int_of_ws ws)) in
        let addr = toec_expr env (int_of_ptr (Env.pd env) e1) in
        ESasgn ([LvIdent glob_mem], Eapp (storewi, [glob_memi; addr; e]))
      | Lvar x  ->
        let lvid = [ec_vars env (L.unloc x)] in
        ESasgn ([LvIdent lvid], e)
      | Laset (_, aa, ws, x, e1) ->
        let e1 = toec_expr env e1 in
        EA.toec_laset env (aa, ws, L.unloc x, e1) e
      | Lasub (aa, ws, len, x, e1) ->
        ESasgn (
          [LvIdent [ec_vars env (L.unloc x)]],
          EA.toec_lasub env (aa, ws, len, x, toec_expr env e1) e
          )

  (* ------------------------------------------------------------------- *)
  (* Instruction extraction *)

  let toec_ty = toec_ty EA.onarray_ty

  let ec_assgn env lv (etyo, etyi) e =
      let e = e |> ec_zeroext (etyo, etyi) |> ec_cast env (ty_lval lv, etyo) in
      (* FIXME: assignments created by this file come after toec_cast, so their
        truncations are added here. Remove once they are created in Rocq. *)
      let e = match ty_lval lv with
        | Bty (U _) as ty -> ec_zeroext (ty, etyo) e
        | _ -> e in
      toec_lval1 env lv e

  (* The destinations of a call, of a system call or of an operator with
     several outputs, where [otys] are the output types and [etys] the types
     of the results of the EasyCrypt procedure or operator. The pass
     normalize_calls makes them variables of the output types, pairwise
     distinct, or [_], which [Regalloc.fill_in_missing_names] replaces by
     fresh variables. [etys] differs from [otys] only for an operator that
     extends the size of its outputs ([BaseOp (Some ws, _)]): its EasyCrypt
     operator returns the outputs at their base size, so a destination of an
     extended output receives an auxiliary variable, then its extension.
     Returns the EasyCrypt destinations and these extensions. *)
  let ec_dests env lvs otys etys =
    let env = Env.new_aux_range env in
    let dest lv (oty, ety) =
      assert (toec_ty env (ty_lval lv) = toec_ty env oty);
      match lv with
      | Lvar x when oty = ety -> LvIdent [ec_vars env (L.unloc x)], []
      | Lvar _ ->
        let aux = Env.create_aux env "aux" (toec_ty env ety) in
        LvIdent [aux], [ec_assgn env lv (oty, ety) (ec_ident aux)]
      | Lnone _ | Lmem _ | Laset _ | Lasub _ -> assert false
    in
    let dests, exts = List.split (List.map2 dest lvs (List.combine otys etys)) in
    dests, List.flatten exts

  let ec_syscall env o =
    match o with
    | Syscall_t.RandomBytes (ws, n) ->
      let n = Conv.int_of_cz n in
      Env.add_randombytes env ws n;
      Format.asprintf "%s.randombytes_%s" syscall_mod_arg (EA.randombytes_suffix ws n)

  let ec_opn pd msfsz asmOp o =
    let s = Format.asprintf "%a" (pp_opn pd msfsz asmOp) o in
    if Ss.mem s keywords then s^"_" else s

  let rec toec_cmd asmOp env c = List.flatten (List.map (toec_instr asmOp env) c)

  and toec_instr asmOp env i =
      match i.i_desc with
      | Cassgn (lv, _, _, (Parr_init _ as e)) ->
          (ec_leaks_es env [e]) @
          [toec_lval1 env lv (ec_ident "witness")]
      | Cassgn (lv, _, _, e) ->
          let ty = ty_expr e in
          (ec_leaks_es env [e]) @
          (ec_leaks_lvs env [lv]) @
          [ec_assgn env lv (ty, ty) (toec_expr env e)]
      | Copn ([], _, Sopn.Opseudo_op (Pseudo_operator.Odeclassify _), [e]) ->
          EScomment (Format.asprintf "declassify %a" pp_ec_ast_expr (toec_expr env e)) ::
          ec_leak_declassify env e
      | Copn ([], _, Sopn.Opseudo_op (Pseudo_operator.Odeclassify_mem len), [e]) ->
          EScomment (Format.asprintf "declassify_mem %a" pp_ec_ast_expr (toec_expr env e)) ::
          ec_leak_declassify_mem env len e
      | Copn ([], _, op, es) ->
          (ec_leaks_opn env es) @
          [EScomment (Format.sprintf "Erased call to %s" (ec_opn (Env.pd env) (Env.msfsz env) asmOp op))]
      | Copn (lvs, _, op, es) ->
          let op' = base_op op in
          (* Since we do not have merge for the moment only the output type can change *)
          let otys,itys = ty_sopn (Env.pd env) (Env.msfsz env) asmOp op es in
          let otys', _ = ty_sopn (Env.pd env) (Env.msfsz env) asmOp op' es in
          let ec_op op = ec_ident (ec_opn (Env.pd env) (Env.msfsz env) asmOp op) in
          let ec_e op = Eapp (ec_op op, List.map (toec_cast env) (List.combine itys es)) in
          (ec_leaks_opn env es) @
          begin match lvs, otys, otys' with
          | [lv], [oty], [oty'] ->
            (ec_leaks_lvs env lvs) @ [ec_assgn env lv (oty, oty') (ec_e op')]
          | _ ->
            let dests, exts = ec_dests env lvs otys otys' in
            ESasgn (dests, ec_e op') :: exts
          end
      | Ccall (lvs, f, es) ->
          let env = Env.new_aux_range env in
          let otys, itys = Env.get_funtype env f in
          let args = List.map (toec_cast env) (List.combine itys es) in
          let leak_lvs = ec_leak_call_lvs env f in
          let dests, _ = ec_dests env lvs otys otys in
          (ec_leaks_es env es) @
          [EScall (leak_lvs @ dests, [Env.get_funname env f], args)] @
          (ec_leak_call_acc env f)
      | Csyscall (lvs, o, es) ->
          let s = Syscall.syscall_sig_u o in
          let otys = List.map Conv.ty_of_cty s.scs_tout in
          let itys =  List.map Conv.ty_of_cty s.scs_tin in
          let args = List.map (toec_cast env) (List.combine itys es) in
          let dests, _ = ec_dests env lvs otys otys in
          (ec_leaks_es env es) @
          [EScall (dests, [ec_syscall env o], args)]
      | Cassert _a -> [(* TODO *)]
      | Cif (e, c1, c2) ->
          let c1 env = toec_cmd asmOp env c1 in
          let c2 env = toec_cmd asmOp env c2 in
          ec_leaking_if env e c1 c2
      | Cwhile (_, c1, e, _, c) ->
          assert (List.is_empty c1); (* c1 is empty after toec_while. *)
          let c env = toec_cmd asmOp env c in
          ec_leaking_while env e c
      | Cfor _ -> assert false (* the for loops are removed by for_to_while *)

  (* ------------------------------------------------------------------- *)
  (* Function extraction *)

  let var2ec_var env x = (List.hd [ec_vars env x], toec_ty env x.v_ty)

  let toec_fun asmOp env f =
      let locals = Sv.elements (locals f) in
      let env = List.fold_left Env.set_var env (f.f_args @ locals) in
      (* Limit the scope of changes for aux variables to the current function. *)
      let env = Env.new_fun env in
      let init = ec_fun_leak_init env f.f_name in
      let stmts = init @ (toec_cmd asmOp env f.f_body) in
      let ec_locals = (Env.aux_vars env) @ (List.map (var2ec_var env) locals) in
      let aux_locals_init = locals
          |> List.filter (fun x -> match x.v_ty with Arr _ -> true | _ -> false)
          |> List.sort (fun x1 x2 -> compare x1.v_name x2.v_name)
          |> List.map (fun x -> ESasgn ([LvIdent [ec_vars env x]], ec_ident "witness"))
      in
      let ret =
          let ret = List.map (fun x -> Pvar (gkvar x)) f.f_ret in
          let ret = List.map (toec_cast env) (List.combine f.f_tyout ret) in
          match ec_leak_ret env f.f_name ret with
          | [x] -> ESreturn x
          | xs -> ESreturn (Etuple xs)
      in
      {
          decl = {
              fname = (Env.get_funname env f.f_name);
              args = List.map (var2ec_var env) f.f_args;
              rtys = ec_leak_rty env f.f_name (List.map (toec_ty env) f.f_tyout);
          };
          locals = ec_locals;
          stmt = aux_locals_init @ stmts @ [ret];
      }

  let toec_funsig env name fsig =
    let dummy_args = List.map (fun ty -> ("_", toec_ty env ty)) fsig.Mprog.fs_tyin in
    let rtys = List.map (toec_ty env) fsig.Mprog.fs_tyout in
    {
      fname = name;
      args = dummy_args;
      rtys
    }
  (* ------------------------------------------------------------------- *)
  (* Program extraction *)

  (* Register the array theory of a global array before the header is printed.
     This must go through the array model: it decides which theories the
     declaration of the global will name. *)
  let add_glob_arrsz env (x,d) =
    match d with
    | Global.Gword _ -> ()
    | Global.Garr(p,t) ->
      let ws, t = Conv.to_array x.v_ty p t in
      let n = Array.length t in
      EA.add_jarray env ws n

  let jmodel env = match Env.arch env with
    | X86_64 -> "JModel_x86"
    | ARM_M _ -> "JModel_arm_m"
    | ARMv8A -> "JModel_arm_a"
    | RISCV  -> "JModel_riscv"

  let lib_slh env = match Env.arch env with
    | X86_64 -> "SLH64"
    | ARM_M _ -> "SLH32"
    | ARMv8A -> "SLH64"
    | RISCV  -> "SLH32"

  let ec_glob_decl env global_options (x,d) =
    let gsign = Option.default global_options.gsign (gsign_of_annot x.v_annot) in
    let signed = gsign = GlobSigned in
    let w_of_z ws z = Eapp (Eident [fmt_Wsz ws; "of_int"], [Econst z]) in
    let gmodel = Option.default global_options.gmodel (gmodel_of_annot x.v_annot) in
    let mk_decl e =
      match gmodel with
      | GlobAbbrev -> Iabbrev (ec_vars env x, e)
      | GlobOp opts -> Iop (ec_vars env x, opts, e)
    in
    match d with
    | Global.Gword(ws, w) ->
      let z = if signed then Conv.z_of_word ws w else Conv.z_unsigned_of_word ws w in
      mk_decl (w_of_z ws z)
    | Global.Garr(p,t) ->
      let ws, t = Conv.to_array ~signed x.v_ty p t in
      mk_decl (Eapp (EA.of_list env ws (Array.length t),
                     [Elist (List.map (w_of_z ws) (Array.to_list t))]))

  let ec_randombytes env =
      let randombytes_decl a (ws, n) =
          let arr_ty = toec_ty env (Arr (ws, n)) in
          {
              fname = Format.asprintf "randombytes_%s" (EA.randombytes_suffix ws n);
              args = [(a, arr_ty)];
              rtys = [arr_ty];
          }
      in
      let randombytes_f (ws, n) =
        let dmap = EA.ec_darray8 env ws n in
        { decl = randombytes_decl "a" (ws, n)
        ; locals = []
        ; stmt = [ESsample ([LvIdent ["a"]], dmap); ESreturn (ec_ident "a")]
        }
      in
      let randombytes =
        Env.randombytes env
        |> List.sort_uniq (fun (ws1, n1) (ws2, n2) -> compare (EA.randombytes_suffix ws1 n1) (EA.randombytes_suffix ws2 n2))
      in
      if List.is_empty randombytes then
        []
      else
        [
          ImoduleType {
            name = syscall_mod_sig;
              funs = List.map (randombytes_decl "_") randombytes;
          };
          Imodule {
            name = syscall_mod;
              params = [];
              ty = Some syscall_mod_sig;
              vars = [];
              funs = List.map randombytes_f randombytes;
          }
        ]

  let toec_prog env asmOp global_options globs funcs =
      let add_glob_env env (x, d) =
        add_glob_arrsz env (x, d);
        Env.set_var env x
      in
      let add_arrsz env f =
        let add env x =
          match x.v_ty with
          | Arr(ws, n) -> EA.add_jarray env ws n
          | _ -> ()
        in
        let vars = vars_fc f in
        Sv.iter (add env) vars
      in
      let env = List.fold_left Env.set_fun env funcs in
      let env = List.fold_left add_glob_env env globs in
      List.iter (add_arrsz env) funcs;

      let funs = List.map (toec_fun asmOp env) funcs in

      let pp_array_theories ats = match Sarraytheory.elements ats with
          | [] -> []
          | l -> [IrequireImport (List.map fmt_array_theory l)]
      in
      let mod_arg =
          if List.is_empty (Env.randombytes env) then []
          else [(syscall_mod_arg, syscall_mod_sig)]
      in
      let glob_imports = [
          IrequireImport ["AllCore"; "IntDiv"; "CoreMap"; "List"; "Distr"];
          IfromRequireImport ("Jasmin", [jmodel env]);
          Iimport [lib_slh env];
      ] in
      let top_mod = Imodule {
          name = "M";
          params = mod_arg;
          ty = None;
          vars = global_leakage_vars env;
          funs;
      } in
      glob_imports @
      (leakage_imports env) @
      pp_array_theories (Env.array_theories env) @
      (List.map (fun glob -> ec_glob_decl env global_options glob) globs) @
      (ec_randombytes env) @
      [top_mod]

  let toec_paramdecl env p =
      match p with
      | Mprog.Param v
      | Glob v -> 
        let name = Env.get_varname env v in
        env, IopA(name,(toec_ty env v.v_ty))
      | Fun _ -> assert false
    
  let toec_modulearg env arg arg_name =
      match arg with
      | Mprog.MaParam e  -> [(arg_name, toec_expr env e)]
      | MaGlob v -> [(arg_name, toec_expr env (Pvar{gs=E.Sglob; gv = v}))]
      | MaFun _ -> []
    
  let in_range s sz i =
    if s = Wsize.Signed &&
       not (Z.lt i (Z.shift_left Z.one ((int_of_ws sz)/2))) then
       Z.sub i (Z.shift_left Z.one (int_of_ws sz))
    else i

  let rec constant_of_expr (e: Prog.expr) : Z.t =
  let open Prog in

  match e with
  | Papp1 (Oword_of_int sz, e) ->
      clamp sz (constant_of_expr e)

  | Papp1(Oint_of_word(s, sz), e) ->
      let i = clamp sz (constant_of_expr e) in
      in_range s sz i

  | Pconst z ->
      z

  | _ -> assert false

  let doglob (x, e) =
    let global_tbl = Hv.create 101 in
    let add_glob x gv = Hv.add global_tbl x gv in
    let get_glob x = Hv.find_option global_tbl (Conv.var_of_cvar x) in
    let mk_word ws e =
      let open Constant_prop in
      let e = Conv.cexpr_of_expr e in
      let e = Wint_word.wi2w_e e in
      let c = const_prop_e (fun _ -> assert false) (Some get_glob) Var0.Mvar.empty e in
      let z = constant_of_expr (Conv.expr_of_cexpr c) in
      Word0.wrepr ws (Conv.cz_of_z (clamp ws z)) in
    let gv =
      match x.v_ty, e with
      | Bty (U ws), GEword e ->
        Global.Gword (ws, mk_word ws e)
      | Arr (_ws, n), GEarray es when List.length es <> n -> assert false
      | Arr (ws, n), GEarray es ->
        let p = Conv.cz_of_int (n * size_of_ws ws) in
        let mk_word_i _ e =
          mk_word ws e
        in
        let t = Warray_.WArray.of_list ws (List.mapi mk_word_i es) in
        Global.Garr(p, t)
      | _, _ -> assert false in
      add_glob x gv;
      x, gv

   let init_args_modapp env ma_args =
    let funs = List.map (fun (param, arg) ->
      let old_fun = Env.get_funname env arg.f_name in
      {new_fun=param; old_fun}
    ) ma_args in
    env, funs




  let toec_mprog mprog env asmOp global_options =
      let add_glob_env env (x, d) =
        add_glob_arrsz env (x, d);
        Env.set_var env x
      in
      let pp_array_theories ats = match Sarraytheory.elements ats with
          | [] -> []
          | l -> [IrequireImport (List.map fmt_array_theory l)]
      in
      let add_arrsz env f =
        let add env x =
          match x.v_ty with
          | Arr(ws, n) -> EA.add_jarray env ws n
          | _ -> ()
        in
        let vars = vars_fc f in
        Sv.iter (add env) vars
      in
      let mod_arg =
          if List.is_empty (Env.randombytes env) then []
          else [(syscall_mod_arg, syscall_mod_sig)]
      in
      let glob_imports = [
          IrequireImport ["AllCore"; "IntDiv"; "CoreMap"; "List"; "Distr"];
          IfromRequireImport ("Jasmin", [jmodel env]);
          Iimport [lib_slh env];
      ] in
      let rec extract_module env m =
           let get_param_name e p = match p with
            | Mprog.Param v
            | Glob v -> 
              let e = Env.set_var e v in
              e, Some (Env.get_varname e v), None
            | Fun f -> 
              let e = Env.set_fun_fsig e "" f in
              e, Some (Env.get_funname e f.name), Some f
           in
          let env, params, pfuns = List.fold_left (fun (e,params,fs) p ->
            let e, param, f = get_param_name e p in
            match param, f with
            | Some param, None -> (e, params @ [param],fs)
            | Some fname, Some f -> (e, params @ [fname], fs @ [f])
            | _ -> assert false
          ) (env,[],[]) m.Mprog.params in
          let env, name = Env.set_module env m.name params in
          let env, init_items, end_items = 
            if params <> [] then
              let theory  = Itheory(true,name) in
              let env, params = List.fold_left (fun acc p ->
                let env,params = acc in
                match p with
                | Mprog.Fun _ -> env, params
                | _ ->
                  let env,param = toec_paramdecl env p in
                  (env,params @ [param])
              ) (env,[]) m.params  in
              env, (theory :: params), [EndTheory(name)]
            else env, [Itheory(false,name)], [EndTheory(name)]
          in
          let env, func_item = 
            if pfuns = [] then env, []
            else
              let mname = name ^ "_args" in
              let env, fun_sigs = List.fold_left (fun (env,fsigs) (f: int Mprog.funsig) -> 
                let fname = Env.get_funname env f.name in
                let fsig = toec_funsig env fname f in
                Env.rename_fun env f (mname^"."^fname), fsigs @ [fsig]
                ) (env,[]) pfuns in
              env, [ImoduleType{name = mname; funs = fun_sigs}]
          in
          let globs = List.map doglob m.globs in
          let env = List.fold_left add_glob_env env globs in
          let glob_items = (List.map (fun glob -> ec_glob_decl env global_options glob) globs) in
          let env, items = List.fold_left (fun (env, items) sm ->
              match sm with
              | Mprog.MsMod sm -> 
                let env, i = extract_module env sm in
                let env =
                  if m.params <> [] then env
                  else 
                    let sm_funs = Env.get_module_funcs env sm.name in
                    let sm_globs = Env.get_module_vars env sm.name in
                    let env = List.fold_left (fun env f -> 
                      Env.add_module_fun env m.name f
                    ) env sm_funs in
                    let env = List.fold_left (fun env v -> Env.add_module_var env m.name v) env sm_globs in
                    env
                in
                env, items @ i
              | MsClone mapp -> 
                let ma_params, ma_func' = Env.get_module env mapp.Mprog.ma_func in
                let env, ma_name' = Env.set_module env mapp.ma_name [] in
                let ma_func_funcs = Env.get_module_funcs env mapp.Mprog.ma_func in
                let env = List.fold_left ( fun env f ->
                  let new_funname = F.mk (String.replace ~str:f.fn_name ~sub:mapp.ma_func ~by:mapp.ma_name |> snd) in
                  let env = Env.add_module_fun env m.name new_funname in
                  let env = Env.add_module_fun env mapp.ma_name new_funname in
                  Env.set_fun_mod env new_funname f mapp.ma_name
                ) env ma_func_funcs in
                let env = List.fold_left ( fun env v ->
                  let new_name = String.replace ~str:v.v_name ~sub:mapp.ma_func ~by:mapp.ma_name |> snd in
                  let new_var = V.mk new_name v.v_kind v.v_ty v.v_dloc v.v_annot in
                  let env = Env.add_module_var env m.name new_var in
                  let env = Env.add_module_var env mapp.ma_name new_var in
                  Env.set_var_mod env new_var v mapp.ma_name
                 ) env (Env.get_module_vars env mapp.Mprog.ma_func) in
                env, items @ [Iclone(ma_func', ma_name', List.concat (List.map2 (toec_modulearg env) mapp.ma_args ma_params))]
            ) (env,[]) m.modules in
          let modapp_f env mapp = 
                let ma_params, ma_func = Env.get_module env mapp.Mprog.ma_func in
                let ma_args_funcs = List.concat (List.map2 (fun param arg ->
                    match arg with
                    | Mprog.MaFun f -> [(param,f)]
                    | _ -> []
                    ) ma_params mapp.Mprog.ma_args ) in
                let _, ma_name = Env.get_module env mapp.ma_name in
                let env,init_args =
                  init_args_modapp env ma_args_funcs
                in
                let ma_func_funcs = Env.get_module_funcs env mapp.Mprog.ma_name in
                let env = List.fold_left ( fun env f ->
                  let fname = Env.get_funname env f in
                  let fs_tyin,fs_tyout = Env.get_funtype env f in
                  let f = { name = f; Mprog.fs_tyin; fs_tyout} in
                  let argsMod = ".M(" ^ ma_name ^"_args)." in
                  let _,new_name = String.replace ~str:fname ~sub:".M." ~by:argsMod in
                  Env.rename_fun env f new_name
                ) env ma_func_funcs in
                env, [IEmod(ma_name,ma_func,init_args)]
          in
          let env,funs = List.fold_left (
            fun (env, items) f ->
              let env, f = match f with
              | Mprog.MsFun f ->
                add_arrsz env f;
                let env = Env.set_fun env f in
                env, [IEfun (toec_fun asmOp env f)]
              | MsModApp modapp -> modapp_f env modapp
              in env, items @ f
          ) (env,[]) m.funs in
          let mod_funcs_args = if pfuns = [] then [] else [(name^"_args",name^"_args")] in
          let top_mod = if funs <> [] then [ImoduleEq {
            name="M";
            params = mod_arg @ mod_funcs_args;
            ty = None;
            vars = global_leakage_vars env;
            funs;
          }] else [] 
          in
          let env = List.fold_left (fun env f ->
            match f with
            | Mprog.MsFun f ->  
              Env.add_module_fun env m.name f.f_name
            | _ -> env
            ) env m.funs 
           in
          let env = List.fold_left ( fun env (g,_) -> Env.add_module_var env m.name g ) env globs in
          let env = Env.exit_module env m.name in
          env, init_items @ func_item @ glob_items @ items @ top_mod @ end_items
      in
      let env, items = List.fold_left (fun acc m ->
        let env, items = acc in
        let env, items_m = extract_module env m in
        (env, items @ items_m)
      ) (env, []) mprog in
      glob_imports @
      (leakage_imports env) @
      pp_array_theories (Env.array_theories env) @
      (ec_randombytes env) @
      items
      
  let pp_prog env asmOp global_options fmt globs funcs =
    Format.fprintf fmt "%a@." pp_ec_prog (toec_prog env asmOp global_options globs funcs)

  let pp_mprog mprog env asmOp global_options fmt =
    Format.fprintf fmt "%a@." pp_ec_prog (toec_mprog mprog env asmOp global_options)

end

(* ------------------------------------------------------------------- *)
(* Program extraction: find used functions and setup env data. *)

let rec used_func f =
  used_func_c Ss.empty f.f_body

and used_func_c used c =
  List.fold_left used_func_i used c

and used_func_i used i =
  match i.i_desc with
  | Cassgn _ | Copn _ | Csyscall _ | Cassert _ -> used
  | Cif (_,c1,c2)     -> used_func_c (used_func_c used c1) c2
  | Cfor(_,_,c)       -> used_func_c used c
  | Cwhile(_, c1, _, _, c2) -> used_func_c (used_func_c used c1) c2
  | Ccall (_,f,_)   -> Ss.add f.fn_name used

(* The functions that declassify a value, directly or through a call. *)
let leaking_funcs funcs =
  let rec leaks_c s c = List.exists (leaks_i s) c
  and leaks_i s i =
    match i.i_desc with
    | Copn (_, _, Sopn.Opseudo_op (Pseudo_operator.Odeclassify _ | Odeclassify_mem _), _) -> true
    | Cassgn _ | Copn _ | Csyscall _ | Cassert _ -> false
    | Cif (_, c1, c2) | Cwhile (_, c1, _, _, c2) -> leaks_c s c1 || leaks_c s c2
    | Cfor (_, _, c) -> leaks_c s c
    | Ccall (_, f, _) -> Sf.mem f s
  in
  let rec fix s =
    let s' =
      List.fold_left (fun s' f -> if leaks_c s' f.f_body then Sf.add f.f_name s' else s') s funcs in
    if Sf.equal s s' then s else fix s'
  in
  fix Sf.empty

let extract ((globs,funcs):('info, 'asm) prog) arch pd msfsz asmOp (model: model) amodel (global_options: global_options) fnames array_dir fmt =
  let save_array_theories array_theories =
    match array_dir with
    | Some prefix ->
        begin
          Sarraytheory.iter (save_array_theory ~prefix) array_theories
    end
    | None -> ()
  in
  let fnames =
    match fnames with
    | [] -> List.map (fun { f_name ; _ } -> f_name.fn_name) funcs
    | fnames -> fnames
  in
  let funcs =
    let f = Regalloc.fill_in_missing_names (Sopn.get_instr_desc pd msfsz asmOp) in
    List.map f funcs in
  let tokeep = ref (Ss.of_list fnames) in
  let dofun f =
    if Ss.mem f.f_name.fn_name !tokeep then
      (tokeep := Ss.union (used_func f) !tokeep; true)
    else false in
  let funcs = List.rev (List.filter dofun funcs) in
  let array_theories = ref Sarraytheory.empty in
  let env = Env.empty arch pd msfsz array_theories in
  let module EA: EcArray = (val match amodel with
    | ArrayOld -> (module EcArrayOld: EcArray)
    | WArray   -> (module EcWArray  : EcArray)
    | BArray   -> (module EcBArray  : EcArray)
  ) in
  let module EE = EcExpression(EA) in
  let module EL: EcLeakage = (val match model with
    | Normal -> (module EcLeakNormal(EE): EcLeakage)
    | ConstantTime -> (module EcLeakConstantTime(EA)(EE): EcLeakage)
    | ConstantTimeGlobal ->
        warning Deprecated Location.i_dummy
          "EasyCrypt extraction for constant-time in CTG mode is deprecated. Use the CT mode instead.";
        (module EcLeakConstantTimeGlobal(EE): EcLeakage)
    | Declassify ->
        let module D = struct let leaking = leaking_funcs funcs end in
        (module EcLeakDeclassify(EA)(EE)(D): EcLeakage)
  ) in
  let module E = Extraction(EA)(EL) in
  let prog = E.pp_prog env asmOp global_options fmt globs funcs in
  save_array_theories (Env.array_theories env);
  prog

let extract_modular mprog arch pd msfsz asmOp (model: model) amodel global_options _fnames array_dir fmt =
   let save_array_theories array_theories =
    match array_dir with
    | Some prefix ->
        begin
          Sarraytheory.iter (save_array_theory ~prefix) array_theories
    end
    | None -> ()
  in
  let array_theories = ref Sarraytheory.empty in
  let env = Env.empty arch pd msfsz array_theories in
  let module EA: EcArray = (val match amodel with
    | ArrayOld -> (module EcArrayOld: EcArray)
    | WArray   -> (module EcWArray  : EcArray)
    | BArray   -> (module EcBArray  : EcArray)
  ) in
  let module EE = EcExpression(EA) in
  let module EL: EcLeakage = (val match model with
    | Normal -> (module EcLeakNormal(EE): EcLeakage)
    | ConstantTime -> (module EcLeakConstantTime(EA)(EE): EcLeakage)
    | ConstantTimeGlobal ->
        warning Deprecated Location.i_dummy
          "EasyCrypt extraction for constant-time in CTG mode is deprecated. Use the CT mode instead.";
        (module EcLeakConstantTimeGlobal(EE): EcLeakage)
    | Declassify -> assert false (*TODO: add logic for the modular extraction*)
  ) in
  let module E = Extraction(EA)(EL) in
  let mprog = E.pp_mprog mprog env asmOp global_options fmt in
  save_array_theories (Env.array_theories env);
  mprog