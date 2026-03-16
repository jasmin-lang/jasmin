open Jasmin
open Cmdliner

val arch : Architecture.architecture Term.t
val call_conv : Glob_options.call_conv Term.t
val idirs : (string * string) list Term.t
val warn : bool Term.t
val after_pass : Compiler.compiler_step Term.t

val parse_and_compile :
  (module Arch_full.Arch
     with type asm_op = 'asm_op
      and type extra_op = 'extra_op) ->
  ?slice:string list ->
  (* keep only these functions and what they use, as [jasminc -slice] *)
  wi2i:bool ->
  (* true => start by replacing wint operation by int operation *)
  Compiler.compiler_step ->
  string ->
  (string * string) list ->
  (unit, ('asm_op, 'extra_op) Arch_extra.extended_op_gen) Prog.prog
* (unit, ('asm_op, 'extra_op) Arch_extra.extended_op_gen)
    Mprog.mpprog
 
