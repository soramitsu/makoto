# Branch address tables and reports

Run the portable checks with the Kamotsu built from this checkout.
The shell test also accepts a previously built executable as its
first argument.

```sh
d=formal/native/reconciliation
sh "$d/branch_tables/test.sh"
python3.12 -OB "$d/branch_helpers.py" --portable
```

The [Makoto reader](src/main.mkt) compares all four models and checks
64 rows per model. The expected top bit, width, sign extension and
hint writes follow from the configuration bits. The driver renders
`BranchObserved.lean` from the validated rows. The shell test checks
its digest against the reference generator, changes each address
field in all four tables together, and suppresses each branch write.
It also checks both probe summaries and the 27 required theorem
reports, including their permitted axiom lists.

The second command uses the existing Sail and C readers to observe
the 64 address routes, 96 conditional outcomes and five parser
controls in the Makoto plan. With `MAKOTO_TEST_CORRESPONDENCE`
set to the [correspondence bundle](../branch-helpers.md#reproduce),
it also checks the stored sources, memory proof dependency, entry
bytes and 1,308 branch scenarios. The archived run requires the
altered probe and theorem to fail. Run the full Lean replay
separately to check the proofs.

In `branch_helpers.py --replay`, the reader checks the 809 parent report
names, reconstructed branch modules, fifteen controls and 1,308 scenarios.
The independent import traversal must cover the whole 827-module union
except `MemoryCallsControls`. Fresh replay also matches the branch logs
exactly. The shell fixture uses jq to test these comparisons on controlled
inventories. The [full procedure](../branch-helpers.md#reproduce) requires
the correspondence bundle.
