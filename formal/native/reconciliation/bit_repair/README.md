# The single-bit write of the Sail runtime

`update_fbits` of Sail 0.19 shifts the new bit instead of a mask. Writing a
zero bit therefore leaves the word unchanged. The reader replaces the body
of the function in `sail.c` and refuses a file that does not contain exactly
the known body once.

```sh
bit_repair repair sail.c    # the changed source
bit_repair patch sail.c     # the change as a unified diff
```

[semantics_bits.sh](../semantics_bits.sh) compiles both versions and compares
their behavior. The [proof](../SemanticsBits.lean) covers both as well. For the
`sail.c` of Sail 0.19 (SHA-256 `d5770a018f6f…`) the repaired source has the
digest `753929735d22…` and the patch `660253a0bc92…`.

```sh
sh formal/native/reconciliation/bit_repair/test.sh
```
