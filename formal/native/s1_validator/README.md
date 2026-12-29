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
```

The launcher checks the parent sources, links the checked objects, runs
four Lean probes, then builds the [independent Rust observer](../../lean/audit/S1/validator_bridge.rs)
offline in a private copy of the crates. It checks the positive transcript
and the position of each of six changed graph edges and eight altered
type verdicts. It compares source inventories and inputs again at exit.
The caller supplies the checked parent objects. Their proof and the
review of the released Windows inputs remain separate prerequisites.
