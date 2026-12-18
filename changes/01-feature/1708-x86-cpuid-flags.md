- `jasminc -cpuid-flags`: the CPUID flags of the x86-64 processor (`avx`,
  `avx2`, `bmi1`, …); the compiler rejects or does not produce the
  instructions the processor does not have. The instruction `BSF` is
  available
  ([PR #1708](https://github.com/jasmin-lang/jasmin/pull/1708)).
