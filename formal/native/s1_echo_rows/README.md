# Echo row proofs

Run `sh formal/native/s1_echo_rows/test.sh` with Kamotsu from this checkout,
jq and shasum. The test checks the full generated module maps, the order of
the proof tables and refusals for malformed syntax and mismatched binders.

To repeat the comparison on the service observations, use the directory
containing `echo.json`, `echo.ukehi` and `echo.statements` and a checked
Echo proof directory containing `EchoParse.olean` and its imports.

```sh
sh formal/native/s1_echo_rows/test.sh --observed "$observations" "$proof"
```

The independent [Lean printer](../../lean/audit/S1/EchoRowSyntax.lean)
reads Core slots 17, 6 and 20. Makoto matches the syntax with 40 parser,
27 shift and 33 frame propositions and emits 27 Lean modules. The test
compares the complete outputs with digests from the original generator.

The [S1 launcher](../../lean/audit/S1/host_call_audit.sh) uses the
[plans](plans.json) for `echo-model`, `echo-rows` and `ports`. These jobs
also bind the claims to the reviewed release, compile the proofs and run
the Lean probes. The [six-function probe](../../lean/audit/S1/EchoSubsetProbe.lean)
checks 115 obligations. The [scheduler probe](../../lean/audit/S1/EchoSelectionProbe.lean)
belongs to the later `echo-records` job.
