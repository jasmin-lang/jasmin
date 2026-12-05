- `#protect_ptr` with `_` or a sub-array as destination, and `#copy` with
  `_`, no longer stop the compiler with an assertion failure: both operators
  now take their size from their argument
  ([PR #1705](https://github.com/jasmin-lang/jasmin/pull/1705)).
