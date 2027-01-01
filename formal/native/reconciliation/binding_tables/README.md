# Argument bounds and reply choices

The [checker](src/main.mkt) builds the two sets of Lean source tables.
The [archive driver](../operand_proofs.sh) checks the pinned inputs, runs
the checker, and either replays the Lean modules or compares the archive
with the regenerated files and report.

* [Argument bounds](../effect-arguments.md) use `--run-arguments` with
  `--selectors DIR --ranges DIR`. The checker indexes the 4,817 programs
  and resolves 721 call positions. The templates in [witnesses.json](witnesses.json)
  describe the allowed proofs for the 38 distinct formulas.
* [Key-specific choices](../integrated.md) use `--run-policy` with
  `--packet DIR --arm DIR --effects DIR`. The checker resolves seven
  decoder reads and the two copies of five execution reads. It checks
  that the assignments agree before replacing the original theorem.

Use `--archive DIR` to check the recorded files or `--out DIR --lean-bin DIR`
to repeat the Lean runs. The host needs a matching Kamotsu and makotoc.

Run the independent fixture comparisons from the repository root with
jq and shasum available.

```sh
sh formal/native/reconciliation/binding_tables/test.sh
```

The expected hashes come from the earlier Python generators on synthetic
inputs. The checks include changed calls, programs, scalar definitions,
read order, policy assignments and a missing theorem. Checking these
fixtures does not replay the archived proof.
