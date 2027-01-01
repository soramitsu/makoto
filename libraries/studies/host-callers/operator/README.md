# Operator policy overlays

Starting with a complete [configuration trial](../README.md#reproduce-the-trials)
and the frozen compiler, run this command from the Makoto workspace root.
Use Python 3.11 or later. Change the paths to the local compiler and trial.

```sh
python3 -B libraries/studies/host-callers/operator/check.py \
    --kamotsu target/makoto/bin/kamotsu "$work/iroha_config"
```

[Extraction](extract.py) checks a SHA-256 inventory of the input files
and creates a temporary Makoto 0.2 private binary. The default export
keeps the contract models on the copied functions. Use `--vectors` for
the earlier finite contracts. The `--original` and `--closed-tests` exports
have identical operator inputs and produce the same private probe.
The scratch overlay changes the effects of `read` and `read_policy`.
Both declarations are covered by the inventory and lie outside the
extracted probe. Each accepted input tree has its own digest, including
the historical exports. Every probe uses `makoto-linear/4`.

The probe includes `operator_profile` through `overlay`, the TOML reader and its proof module,
and the callees needed by the overlay. `Bootstrap`, `PolicyIssue`, the
admission and policy records and defaults, and the Edwards functions
become private to the binary. The probe copies the Edwards group order
and private specification predicates from the interface. The two defaults,
Edwards scalar helper and Edwards field type have distinct names to avoid
conflicts. The strengthened probe also copies the `Policy` defaults
postcondition used by `initial`. Calls to those definitions use local names.
The `overlay` loop and the assignment and classification logic are unchanged.

The dependency library keeps the span type and UTF-8 validator with its
two examples from `payload`. The seven BLS tests and seven Edwards tests
stay in the full trial. They are omitted from this probe, which calls
the original key validators.

The six operator tests in the binary return false if an original assertion
condition fails. This exercises all 14 conditions, including the network ID
test and the 13 assertions that were open in the original export. The [driver](driver.mkt)
requests the wide slice domain with a clock observation. It calls the
overlay on successive sources with nonzero start offsets and invalid
UTF-8 bytes outside the selected spans. The [comparison](check.py)
checks the acceptance flag separately from the policy issue. A syntactically
valid setting can still report an unsupported policy. It checks the values
of the selected settings, including changes across source boundaries.

The inputs exercise dotted names, quoted keys, ordinary tables, inline
tables, array tables, invalid types, signed and unsigned limits, and
out-of-range values. They include repeated settings across sources and
multiple unsupported policies, which must retain the first reported issue.

## Measured scope

On Linux x86-64 the scratch exports replayed 5,727 of 5,727 obligations
for `--original` and 6,218 of 6,218 each for `--vectors` and the default
model export. The earlier Apple ARM64 runs measured 6,218 of 6,218
for the finite contracts and 5,727 of 5,727 for the original export.
All used `makoto-linear/4` with Lean and elan hidden and no evidence cache.
The 14 original test conditions passed at runtime. These conditions are
outside that proof total. The comparison matched 545 source overlays in
525 scenarios covering all 17 issue classes, including `Known`. It
rejected one altered result in each of 17 output fields and five
truncated or surplus inputs to the test driver.

No source files are opened by the test binary. The probe ends before
`finish`, so it checks classification and assignment only. It makes no
claim about complete node admission, filesystem traversal or policy digests.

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
