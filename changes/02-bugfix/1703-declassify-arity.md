- `#declassify` with no argument is now rejected with a typing error at the
  instruction, as with two or more arguments, instead of stopping the compiler
  with the uncaught exception `Failure("hd")`
  ([PR #1703](https://github.com/jasmin-lang/jasmin/pull/1703);
  fixes [#1687](https://github.com/jasmin-lang/jasmin/issues/1687)).
