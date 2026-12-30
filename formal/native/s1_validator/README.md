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
checked directory. The [Makoto driver](src/flow.mkt) selects 21 proof
modules and 85 named conclusions and checks the staged Rust test digest.
The [private Rust test](../../lean/audit/S1/validator_join.rs) recomputes
4,225 joins of 65 optional states, 48 branch traces and six nested
verdicts. It also validates each of the 15 original Windows programs
and compares the initial state and each outer statement exit of the
71 selected bodies with the [Lean trace](../../lean/audit/S1/ValidatorBridgeJoinTraceProbe.lean).
The 835 observations include the package, slot, position and all five
fields of each live state. Echo slots 7, 10 and 14 remain outside this
comparison.

The portable test checks the module order, theorem list, four compressed
Lean tables, two selection reports and 16 changed streams. The full
comparison above runs the Rust validator, checks every original answer
and locates seven join, four branch, one nested and four Windows
mismatches.
