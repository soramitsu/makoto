# Conditional decoder entries

The [reader](src/main.mkt) checks the outer `ConditionPassed` gate in
Sail and in the generated C. It removes the true branch from the C
decoder and matches both remaining ends against [one template](OUTER.c.in).
This keeps the branch test, labels, result and return tied to the same
numbered names. Comments and strings in the body do not contribute
braces. The two body hashes cover the original bytes.

* `outer` checks pairs of source and generated bodies. `domain` also
  checks execution targets and the live and pruned argument lists for
  1,022 decoders. Both modes reject a constant source condition, a
  constant generated condition and an inverted C test at each site.
* `support` checks the source register and helper chain and compares
  both C wrappers with the [getter](GET.c.in) and [pass](PASS.c.in)
  templates. The [condition reader](../condition_programs/src/main.mkt)
  checks the internals of `ConditionHolds` and its declaration controls.
* `uses` selects 811 direct writes and 46 local histories. The decoder,
  the trace and its reply list must agree on the condition.
* `harness` checks the three required prototypes and emits the
  [C trial](NATIVE.c.in) in sorted decoder order. `observations`
  independently computes the expected 229,696 bytes. Each of the 112
  failing NZCV and condition pairs contributes 1,022 skip records.

Run `sh formal/native/reconciliation/condition_entry/test.sh` with jq
and a checkout build of Kamotsu and makotoc. It checks body hashes,
template binding, an entire generated domain, write projection, driver
bytes, the independent observation stream and 27 rejected changes.
The [packet command](../execution-sites.md#reproduction) uses
`operand_proofs.py --run-condition` with the original reports and
repaired Arm object. The [entry theorem](../EntryCondition.lean)
takes the stored condition as an input.
