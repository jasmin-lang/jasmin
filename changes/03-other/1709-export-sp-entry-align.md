- An export function whose stack frame needs no more alignment than the one
  that its caller guarantees for the stack pointer (32 bits on ARMv7-M and
  ARMv8-M, 128 bits on ARMv8-A, 8 bits on x86-64 and RISC-V) allocates its
  frame by subtraction: it neither saves nor realigns the stack pointer. The
  correctness theorem of the compiler assumes that alignment at the entry of
  export functions
  ([PR #1709](https://github.com/jasmin-lang/jasmin/pull/1709)).
