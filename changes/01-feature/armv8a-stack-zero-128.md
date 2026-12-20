- armv8a: the stack can be zeroized by 128-bit steps (`stackzerosize=u128`),
  which store a vector register, V31, that is set to zero. This is now the
  default clear step on this architecture, where the frames are 16-byte
  aligned; a smaller one (`-stack-zero-size=u64`, `stackzerosize=u64`)
  keeps the vector registers untouched.
