- The total semantics gives `undefined_flag` to the flags an instruction leaves
  undefined, as the EasyCrypt model does: OF of the x86 shifts and rotations
  when the masked count is not 1, the carry of the ARM shifts by a register at
  a zero amount. For these ARM shifts, N and Z are defined at a zero amount
  ([PR #1710](https://github.com/jasmin-lang/jasmin/pull/1710)).
