# SVE pattern-count call sites

[The native reader](src/main.mkt) joins independently classified Sail
and C bodies with the execution signatures and operand tables. The
[host](../operand_proofs.py) supplies the pinned parent files and passes
the generated C through the shared statement parser.

* `catalog` searches both bodies of every live execution symbol and
  requires agreement on the 64 routines that call the count decoder.
* `target` compares the two [body classifications](../vector_reader/src/counts.mkt),
  reconstructs the parameter order and finite domains, and computes
  the two body digests.
* `bindings` follows each label to its original source call and operand
  row. It checks the chosen vector length, element and scalar widths
  and control argument. The 176 distinct calls must cover all matching
  source calls, 64 decoders, 64 targets and 80 distinct indices in
  each of the operand and program tables.
* `mutations` emits the 272 changes to the two body readers' inputs.
  The host replays the readers on each change and adds the nine
  [helper mutations](../reply_tables/README.md).
* `groups` accounts for the [89,600 enabled trials](../count_trials/src/main.mkt)
  by operation.

Run `sh formal/native/reconciliation/count_sites/test.sh` with matching
Kamotsu and jq on PATH. The fixture uses the trial generator's synthetic
signatures and a separate operand table. It checks the canonical rows
and call list against digests from the original readers, and exercises
18 rejections. The [packet replay](../inner-effects.md) also requires
the model, prior proof sources and the recorded native observations.
