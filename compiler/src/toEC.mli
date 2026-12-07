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

val string_of_gmodel : gmodel -> string

(* How the machine words of global variables are printed: as signed integers
   (in [-2^(n-1), 2^(n-1))) or as unsigned ones (in [0, 2^n)).  Both denote the
   same words; unsigned values avoid the unary minus. *)
type gsign =
  | GlobSigned
  | GlobUnsigned

val string_of_gsign : gsign -> string

(* How global variables are extracted, as given by the --global-model
   command-line option of jasmin2ec. *)
type global_options = {
  gmodel : gmodel;
  gsign : gsign;
}

val default_global_options : global_options

val gmodel_of_annot : Annotations.annotations -> gmodel option
val gsign_of_annot : Annotations.annotations -> gsign option

val ty_expr : Prog.expr -> Prog.ty
val ty_lval : Prog.lval -> Prog.ty
val extract :
  ('info, ('asm_op, 'extra_op) Arch_extra.extended_op_gen) Prog.prog ->
  Architecture.architecture ->
  Wsize.wsize ->
  Wsize.wsize ->
  ('asm_op, 'extra_op) Arch_extra.extended_op_gen Sopn.asmOp ->
  Utils.model ->
  amodel ->
  global_options ->
  string list ->
  string option ->
  Format.formatter ->
  (string * string) list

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

val ws2bytes : Wsize.wsize -> int
module Swi : Utils.Set.S with type elt = Wsize.wsize * int
val ec_keyword : string list
val syscall_mod_arg : string
val syscall_mod_sig : string
val syscall_mod : string
val internal_keyword : string list
val keywords : Utils.Ss.t
val pp_length : Format.formatter -> int -> unit
val fmt_Wsz : Wsize.wsize -> string
val fmt_op2 : Format.formatter -> Operators.sop2 -> unit
val fmt_access : Warray_.arr_access -> string
val pp_ec_ident : Format.formatter -> string list -> unit
val pp_ec_ast_expr : ec_expr Utils.pp
val pp_ec_op2 : Format.formatter -> ec_op2 * ec_expr * ec_expr -> unit
val pp_ec_op3 :
  Format.formatter -> ec_op3 * ec_expr * ec_expr * ec_expr -> unit
val pp_ec_lvalue : Format.formatter -> ec_lvalue -> unit
val pp_ec_lvalues : Format.formatter -> ec_lvalues -> unit
val pp_ec_ast_stmt : Format.formatter -> ec_stmt -> unit
val pp_ec_ast_instr : ec_instr Utils.pp
val pp_ec_vdecl : Format.formatter -> string * string -> unit
val pp_ec_fun_decl : Format.formatter -> ec_fun_decl -> unit
val pp_ec_fun : Format.formatter -> ec_fun -> unit
val pp_import_Int : Format.formatter -> unit -> unit
val fmt_th : Format.formatter -> string * string -> unit
val fmt_bytearray_decl : Format.formatter -> int -> unit
val ec_ident : string -> ec_expr
val ec_aget : ec_expr -> ec_expr -> ec_expr
val ec_int : int -> ec_expr
val glob_mem : string list
val glob_memi : ec_expr
val ec_apps1 : string -> ec_expr -> ec_expr
val ec_zeroext_sz :
  Wsize.wsize * Wsize.wsize -> ec_expr -> ec_expr
val ec_zeroext :
  'a Prog.gty * 'a Prog.gty -> ec_expr -> ec_expr
val toec_ty :
  ('a -> Wsize.wsize -> 'b -> string) ->
  'a -> 'b Prog.gty -> string
val randombytes_suffix_dfl : Wsize.wsize -> int -> string
val base_op :
  ('a, 'b) Arch_extra.extended_op_gen Sopn.sopn ->
  ('a, 'b) Arch_extra.extended_op_gen Sopn.sopn
val int_of_word :
  Wsize.wsize -> 'a Prog.gexpr -> 'a Prog.gexpr
val int_of_ptr :
  Wsize.wsize -> 'a Prog.gexpr -> 'a Prog.gexpr
