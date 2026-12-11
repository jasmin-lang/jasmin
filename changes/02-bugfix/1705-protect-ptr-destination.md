- `#protect_ptr` with `_` or a sub-array as destination, and `#copy` with
  `_`, no longer stop the compiler with an assertion failure. The operators
  that pretyping builds with a dummy size or type now take it from their
  arguments, `#swap` included, which no longer takes it from its first
  destination. `_ = #copy(a)` is now an error at the instruction
  ([PR #1705](https://github.com/jasmin-lang/jasmin/pull/1705)).
