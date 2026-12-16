# Operator policy overlays

Starting with a complete [configuration trial](../README.md#reproduce-the-trials)
and the frozen compiler, run this command from the Makoto workspace root.
Use Python 3.11 or later. Change the paths to the local compiler and trial.

```sh
python3 -B libraries/studies/host-callers/operator/check.py \
    --kamotsu target/release/kamotsu "$work/iroha_config"
```

[Extraction](extract.py) checks a SHA-256 inventory of the input files
and creates a temporary Makoto 0.2 private binary. It includes
`operator_profile` through `overlay`, the TOML reader and its proof module,
and the callees needed by the overlay. `Bootstrap`, `PolicyIssue`, the
admission and policy records and defaults, and the Edwards functions
become private to the binary. The probe copies the Edwards group order
and private specification predicates from the interface. The two defaults
and Edwards field type have distinct names to avoid conflicts. Calls to
those definitions use local names. The `overlay` loop and the assignment
and classification logic are unchanged.

The dependency library keeps the span type and UTF-8 validator with its
two examples from `payload`. The seven BLS tests and seven Edwards tests
stay in the full trial. They are omitted from this probe, which calls
the original key validators.

The six operator tests in the binary return false if an original assertion
condition fails. This exercises all 14 conditions, including the previously
proved network ID test and the 13 open assertions. The [driver](driver.mkt)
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

On Apple ARM64 the checked native binary replayed 5,216 of 5,216 obligations
under `makoto-linear/4`, with Lean and elan hidden and no evidence cache.
The 14 original test conditions passed at runtime. These conditions are
outside that proof total. The comparison matched 545 source overlays in
525 scenarios covering all 17 issue classes, including `Known`. It
rejected one altered result in each of 17 output fields and five
truncated or surplus inputs to the test driver.

No source files are opened by the test binary. The probe ends before
`finish`, so it checks classification and assignment only. It makes no
claim about complete node admission, filesystem traversal or policy digests.

## Open proof work

The TOML reader constrains each step of the cursor.
The operator's `overlay` loop lacks an invariant tying its mutation of
`Settings` and `seen` to the scanned prefix. Its signature has no
postcondition conveying these results to the tests. The five affected
test functions still need those facts, even when every runtime case passes.

One decomposition is to specify `initial` and the first-issue rule in
`issue`, then specify path recognition and the changed and unchanged
settings for each supported field. Relate the loop to a fold over the
cursor's transitions, including failures and the duplicate bit mask.
The completed fold must determine the requested result for each original
literal. Recheck the same 13 obligation IDs against the complete trial
to establish proof progress.
