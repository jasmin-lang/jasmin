val doit :
  Wsize.wsize -> Wsize.wsize -> 'asm Sopn.asmOp ->
  (unit, 'asm) Prog.prog -> (unit, 'asm) Prog.prog
(** This step has two purposes:
1/ Fix the size or type information of the operators that pretyping builds with
a dummy value (#copy, #swap, #spill, #unspill, #declassify, #protect_ptr,
#randombytes): it is computed from the types of their arguments. The type of
a [_] destination of these operators is then the type of the result.
2/ Replace x = y with #copy, when x and y are arrays and at least one of them
is a reg array. This #copy will be transformed into a loop later.
This is optional: !Glob_options.introduce_array_copy
*)
