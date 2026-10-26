(* -------------------------------------------------------------------- *)
open Wsize
open Prog

val z_of_nat  : Datatypes.nat -> Z.t
val int_of_nat : Datatypes.nat -> int
val nat_of_int : int -> Datatypes.nat

val cz_of_int   : int -> BinNums.coq_Z
val int_of_cz : BinNums.coq_Z -> int

val pos_of_z : Z.t -> BinNums.positive
val z_of_pos : BinNums.positive -> Z.t

val cz_of_z : Z.t -> BinNums.coq_Z
val z_of_cz : BinNums.coq_Z -> Z.t

val word_of_z : wsize -> Z.t -> Word0.word
val int64_of_z : Z.t -> Word0.word
val int32_of_z : Z.t -> Word0.word
val z_of_int256 : Word0.word -> Z.t
val z_of_int128 : Word0.word -> Z.t
val z_of_int64 : Word0.word -> Z.t
val z_of_int32 : Word0.word -> Z.t
val z_of_int16 : Word0.word -> Z.t
val z_of_int8 : Word0.word -> Z.t
val z_of_word : wsize -> Word0.word -> Z.t
val z_unsigned_of_word : wsize -> Word0.word -> Z.t

(* -------------------------------------------------------------------- *)
val cty_of_ty : Prog.ty -> Type.atype
val ty_of_cty : Type.atype -> Prog.ty

(* -------------------------------------------------------------------- *)
val cvar_of_var : var -> Var0.Var.var
val var_of_cvar : Var0.Var.var -> var
val vari_of_cvari : Expr.var_i -> var L.located

val csv_of_sv : Sv.t -> Var0.SvExtra.Sv.t
val sv_of_csv : Var0.SvExtra.Sv.t -> Sv.t

val lval_of_clval : Expr.lval -> Prog.lval
val clval_of_lval : Prog.lval -> Expr.lval

val cexpr_of_expr : Prog.expr -> Expr.pexpr
val expr_of_cexpr : Expr.pexpr -> expr

val cufdef_of_fdef : (unit, 'asm) func -> Var0.funname * 'asm Expr._ufundef
val fdef_of_cufdef : Var0.funname * 'asm Expr._ufundef -> (unit, 'asm) func

val cuprog_of_prog : (unit, 'asm) prog -> 'asm Expr._uprog
val prog_of_cuprog : 'asm Expr._uprog -> (unit, 'asm) prog

val csfdef_of_fdef : ('info, 'asm) sfundef -> Var0.funname * 'asm Expr._sfundef
val fdef_of_csfdef : Var0.funname * 'asm Expr._sfundef -> (unit, 'asm) sfundef

val prog_of_csprog : 'asm Expr._sprog -> (unit, 'asm) sprog

(* [signed] (true by default) tells whether the elements are returned as signed
   integers (in [-2^(n-1), 2^(n-1))) or as unsigned ones (in [0, 2^n)). *)
val to_array :
  ?signed:bool ->
  Prog.ty -> BinNums.coq_Z -> Warray_.WArray.array -> wsize * Z.t array

val error_of_cerror :
  (Format.formatter -> Compiler_util.pp_error -> unit) ->
   Compiler_util.pp_error_loc -> Utils.hierror

(* ---------------------------------------------------- *)
val fresh_var_ident : v_kind -> IInfo.t -> Uint63.t -> Name.t -> Type.atype -> var

(** A generator of fresh variables like [fresh_var_ident], whose variables
    carry the annotation [Annotations.removable]; each call gives a generator
    with its own memoisation. *)
val fresh_removable_var_ident :
  unit -> v_kind -> IInfo.t -> Uint63.t -> Name.t -> Type.atype -> var
