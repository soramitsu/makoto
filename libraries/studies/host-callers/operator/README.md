# Operator policy overlays

Starting with a complete [configuration trial](../README.md#reproduce-the-trials),
run this command from the Makoto workspace root.

```sh
sh libraries/studies/host-callers/diagnostics/compare.sh operator "$work/iroha_config"
```

It needs a C11 compiler and the Makoto tools. See
[Comparison programs](../diagnostics/README.md#comparison-programs) for the
settings.

The [comparison](../diagnostics/operator.mkt) calls the linked
`operator_profile::overlay`. The build leaves out the contracts of the TOML
reader and of `operator_profile`, which `CHECKED=1` keeps. The scratch copy
makes `Settings`, `initial` and `overlay` visible and appends an
[accessor](../diagnostics/operator_access.mkt) that reads the selected
fields. The export itself never changes. The
[peer examples](../diagnostics/peer_examples.mkt) run the six original
operator tests and the tests of the BLS and Edwards modules.

The program calls the overlay on successive sources with a nonzero start
offset and invalid UTF-8 bytes around the selected span. It checks the
acceptance flag separately from the policy issue. A syntactically valid
setting can still report an unsupported policy. It compares the values of the
selected settings, including changes across sources, with classifications
written in the program.

The inputs exercise dotted names, quoted keys, ordinary tables, inline
tables, array tables, invalid types, signed and unsigned limits, and
out-of-range values. They include repeated settings across sources and
multiple unsupported policies, which must retain the first reported issue.

## Measured scope

The comparison matches 545 source overlays in 525 scenarios covering all 17
issue classes, including `Known`. It also changes each of the 17 fields of a
result and requires the comparison to notice.

No source files are opened. The program ends before `finish`, so it checks
classification and assignment only. It makes no claim about complete node
admission, filesystem traversal or policy digests.

## Linked source proofs

The complete strengthened configuration trial replayed 12,559 of 12,559
obligations under `makoto-linear/4`. All 13 formerly open assertion IDs
in the five affected operator tests replayed with
`makoto-linear/4-finite-contracts/1`. The test functions matched the
originals byte for byte. The strengthened definitions specify policy defaults, path
matching, first-issue preservation and bounds on controls. The finite
contracts on `initial` and `overlay` establish results for listed inputs.
They leave the behavior of unlisted inputs subject to the general
contracts. Use the [full configuration trial](../README.md#reproduce-the-trials)
to reproduce that proof inventory.
