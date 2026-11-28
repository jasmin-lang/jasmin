# CPUID flags of x86-64

The x86-64 back-end is parameterized by the processor that runs the program:
the CPUID flags it has, beyond the x86-64 baseline (which includes SSE and
SSE2). By default, the processor has every flag; the option `-cpuid-flags` of
`jasminc` lists the ones it has, separated by commas:

```
jasminc -cpuid-flags avx,avx2,bmi1,bmi2 file.jazz
```

The flags are the following.

| Flag         | Instructions                                                      |
|--------------|-------------------------------------------------------------------|
| `avx`        | the instructions on vectors of 128 bits, and the moves, shuffles and tests on vectors of 256 bits |
| `avx2`       | the instructions that compute on integers in vectors of 256 bits, the variable shifts, the broadcasts and the permutations |
| `bmi1`       | `ANDN`, `TZCNT`                                                   |
| `bmi2`       | `MULX`, `PDEP`, `PEXT`, `RORX`, `SARX`, `SHLX`, `SHRX`            |
| `adx`        | `ADCX`, `ADOX`                                                    |
| `lzcnt`      | `LZCNT`                                                           |
| `popcnt`     | `POPCNT`                                                          |
| `aes`        | the AES instructions on 128 bits                                  |
| `vaes`       | the AES instructions on 256 bits                                  |
| `pclmulqdq`  | `PCLMULQDQ`, and `VPCLMULQDQ` on 128 bits                         |
| `vpclmulqdq` | `VPCLMULQDQ` on 256 bits                                          |
| `rdtscp`     | `RDTSCP`                                                          |
| `sha`        | `SHA256RNDS2`, `SHA256MSG1`, `SHA256MSG2`                         |

The flags each instruction needs are given by `x86_op_cpuid` in
`proofs/compiler/x86_instr_decl.v`; an instruction is valid on the processor
when the processor has all of them.

Then:

- an intrinsic that needs a flag the processor does not have is rejected by
  the typing of the program; this includes the operators that are compiled to
  several instructions, such as `#set0_256` (`VPXOR`) or `#MULX` (`MULX`);
- an operator of the language (for instance `+16u16` on `u256`) is lowered to
  an instruction only when the processor has it, and it is otherwise left
  untranslated, so that the compilation fails;
- `#protect` on a vector is not lowered when the processor does not have the
  instructions it uses (`VPINSR`, `VPOR`, and `VINSERTI128` on 256 bits);
- the moves of vectors that the compiler introduces (spilling) need `avx`, and
  the stack zeroization with a vector size needs the flags of `VPXOR` and
  `VMOVDQU` (`avx`, and `avx2` on 256 bits).

## Instructions that run as others

Most instructions raise an invalid opcode exception on a processor that does
not have their flag: the VEX-encoded ones (`avx`, `avx2`, `bmi1` and `bmi2`
but `TZCNT`), and the others, whose opcodes do not exist without the flag.
Two do not: `TZCNT` is encoded as `BSF` with a `REP` prefix, and `LZCNT` as
`BSR` with a `REP` prefix, so that a processor without `bmi1` (respectively
`lzcnt`) ignores the prefix and runs `BSF` (respectively `BSR`) instead:

- `BSF` agrees with `TZCNT` on a non-zero argument, but on zero it leaves its
  destination undefined, where `TZCNT` gives the size of the operand, and it
  sets the flags differently;
- `BSR` gives the index of the most significant bit set, that is the size of
  the operand minus one minus what `LZCNT` gives.

The program then computes something else than its semantics, without any
error. A program compiled for such a processor must therefore not use `TZCNT`
or `LZCNT`, which `-cpuid-flags` enforces; it can use `BSF` and `BSR`, whose
semantics is defined on a non-zero argument only.
