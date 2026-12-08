The option -cpuid-flags lists the CPUID flags of the x86-64 processor; by
default, the processor has all of them.

An intrinsic that needs a flag the processor does not have is rejected.

  $ cat > permq.jazz << EOF
  > export fn f(reg u256 x) -> reg u256 {
  >   x = #VPERMQ(x, 0x1b);
  >   return x;
  > }
  > EOF
  $ ../jasminc -cpuid-flags avx2 permq.jazz -o permq.s
  $ ../jasminc -cpuid-flags avx permq.jazz -o permq.s
  "permq.jazz", line 2 (7-13):
  typing error: the intrinsic VPERMQ is not available on this processor: it needs the CPUID flags avx2
  [1]

An operator is lowered to an instruction only when the processor has it.

  $ cat > vadd.jazz << EOF
  > export fn f(reg u256 x y) -> reg u256 {
  >   x = x +16u16 y;
  >   return x;
  > }
  > EOF
  $ ../jasminc -cpuid-flags avx2 vadd.jazz -o vadd.s
  $ ../jasminc -cpuid-flags avx vadd.jazz -o vadd.s
  "vadd.jazz", line 2 (2-17):
  compilation error in function f:
  linearization: The following assignment remains:
  XMM0 = XMM0 +16u16 XMM1
  Is there an instruction in the target architecture that can implement it?
  More information may be found online: https://jasmin-lang.readthedocs.io/en/stable/misc/faq.html#linearization
  [1]

  $ cat > andn.jazz << EOF
  > export fn f(reg u64 x y) -> reg u64 {
  >   x = !x & y;
  >   return x;
  > }
  > EOF
  $ ../jasminc -cpuid-flags bmi1 andn.jazz -o andn.s
  $ ../jasminc -cpuid-flags "" andn.jazz -o andn.s
  "andn.jazz", line 2 (2-13):
  compilation error in function f:
  linearization: The following assignment remains:
  RAX = !64u RDI &64u RSI
  Is there an instruction in the target architecture that can implement it?
  More information may be found online: https://jasmin-lang.readthedocs.io/en/stable/misc/faq.html#linearization
  [1]

The operators that are compiled to several instructions need the flags of
these instructions.

  $ cat > mulx.jazz << EOF
  > export fn f(reg u64 x y) -> reg u64 {
  >   reg u64 h l;
  >   h, l = #MULX(x, y);
  >   h ^= l;
  >   return h;
  > }
  > EOF
  $ ../jasminc -cpuid-flags bmi2 mulx.jazz -o mulx.s
  $ ../jasminc -cpuid-flags "" mulx.jazz -o mulx.s
  "mulx.jazz", line 3 (10-14):
  typing error: the intrinsic MULX is not available on this processor: it is compiled to MULX, which needs the CPUID flags bmi2
  [1]

  $ cat > set0.jazz << EOF
  > export fn f() -> reg u256 {
  >   reg u256 x;
  >   x = #set0_256();
  >   return x;
  > }
  > EOF
  $ ../jasminc -cpuid-flags avx2 set0.jazz -o set0.s
  $ ../jasminc -cpuid-flags avx set0.jazz -o set0.s
  "set0.jazz", line 3 (7-15):
  typing error: the intrinsic set0_256 is not available on this processor: it is compiled to VPXOR, which needs the CPUID flags avx2
  [1]

  $ cat > protect.jazz << EOF
  > export fn f(reg u256 x) -> reg u256 {
  >   reg u64 msf;
  >   msf = #init_msf();
  >   x = #protect_256(x, msf);
  >   return x;
  > }
  > EOF
  $ ../jasminc -cpuid-flags avx,avx2 protect.jazz -o protect.s
  $ ../jasminc -cpuid-flags avx protect.jazz -o protect.s
  "protect.jazz", line 4 (7-18):
  typing error: the intrinsic protect_256 is not available on this processor: it is compiled to VINSERTI128, which needs the CPUID flags avx2; VPOR, which needs the CPUID flags avx2
  [1]

The flags are checked.

  $ ../jasminc -cpuid-flags avx3 andn.jazz -o andn.s 2>&1 | head -1
  ../jasminc: unknown CPUID flag avx3 (expected one of avx, avx2, bmi1, bmi2, adx, lzcnt, popcnt, aes, pclmulqdq, vaes, vpclmulqdq, rdtscp, sha).
