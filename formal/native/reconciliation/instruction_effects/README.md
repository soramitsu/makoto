# A64 effects

`effects(terms, instruction, runtime)` gives the register changes and memory accesses of one decoded instruction as [bit-vector terms](../solver_terms). It replaces the Python classes `Effects` (`runtime` false) and `RuntimeEffects` (`runtime` true). The rules are written by hand and do not come from SLEIGH or the emulator.

- `input` and `change` look up a register by its key. Keys 0 to 30 are `x0` to `x30`, 31 is `sp`, 32 to 63 are `q0` to `q31`, 64 is `nzcv` and 65 is `pc`.
- `writes`, `addresses` and `values` describe the accesses in order. The value of a load is a fresh variable.
- `problem` holds the refusal text for an instruction without a rule.

The test program [`effect_rows`](../effect_rows) prints the terms for a file of little-endian words. Its fixtures hold 424 words in plain mode and 445 in runtime mode with the rows that the Python classes gave.

```sh
sh formal/native/reconciliation/effect_rows/test.sh
```

The rules refuse some words that the Python classes accepted with a wrong or partial meaning. These are `dup` from an element, `ld1r` to one doubleword, 32-bit operations on `wsp`, a store with the zero register as index, and writeback that overlaps the transfer registers.

As in the Python classes, `movi` places its immediate in the low 64 bits of the register. This is right for a zero immediate and for the scalar form. The comparison with SLEIGH reports a difference for other vector forms.
