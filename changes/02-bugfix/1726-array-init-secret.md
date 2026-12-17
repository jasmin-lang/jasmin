- SCT checker: `ArrayInit` now initializes its values as `secret`,
  as initializing it to `public` (or `transient` without further changes)
  is unsound
  ([PR #1726](https://github.com/jasmin-lang/jasmin/pull/1726)).
