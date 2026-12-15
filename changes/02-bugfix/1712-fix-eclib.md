- The EasyCrypt models of `RCL` and `RCR` compute the `OF` flag correctly.
  `SHL`, `SHLD`, `SHR`, `SHRD` and `SAR` used to compute the `PF` flag
  incorrectly, they now systematically set it to undefined.
  ([PR #1712](https://github.com/jasmin-lang/jasmin/pull/1712)).
