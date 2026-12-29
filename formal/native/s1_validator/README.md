# S1 validator comparison

Run `sh formal/native/s1_validator/test.sh` with a Kamotsu built from this
checkout. The fixture supplies fixed counts, graph edges, type
classifications and declarations. The checker uses `std::index_rows`
to reconstruct the ordered input for the Rust comparison and to make
one change at a time. The fixture exercises data handling without Lean.

For a fresh comparison, follow the [call-obligations procedure](../../lean/audit/S1/real_goals.md).
Use the resulting checked directory, including its fifteen Windows Core
files, and a new work directory.

```sh
sh formal/lean/audit/S1/validator_bridge.sh \
  --checked /tmp/s1-call-obligations --work /tmp/s1-validator-bridge
sh formal/lean/audit/S1/validator_join.sh \
  --checked /tmp/s1-call-obligations --work /tmp/s1-validator-join
```

The launcher checks the parent sources, links the checked objects, runs
four Lean probes, then builds the [independent Rust observer](../../lean/audit/S1/validator_bridge.rs)
offline in a private copy of the crates. It checks the positive transcript
and the position of each of six changed graph edges and eight altered
type verdicts. It compares source inventories and inputs again at exit.
The caller supplies the checked parent objects. Their proof and the
review of the released Windows inputs remain separate prerequisites.

The [join comparison](../../lean/audit/S1/validator_join.sh) uses the same
checked directory. The [Makoto driver](src/flow.mkt) selects seven
modules and 36 named conclusions, checks the staged Rust test digest,
and prepares 4,225 joins of 65 optional states and 48 branch traces.
The [private Rust test](../../lean/audit/S1/validator_join.rs) recomputes
each join and executes each branch with the validator. It receives only
the rows. The driver checks both the success transcript and the locations
of seven join and four branch mismatches.

The portable test uses the two compressed Lean probe transcripts. The
digests cover the original module order, theorem list, both input streams
and all eleven changed streams. Run the full comparison above to check
the current validator and Lean definitions.
