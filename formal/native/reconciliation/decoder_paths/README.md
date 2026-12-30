# Ordered decoder paths

The [checker](src/main.mkt) checks event order, call guards, selector arms
and exception payloads against the [return inventory](../decoder_exits/README.md)
and the [selector inventory](../length_selectors/README.md). Source events
and C statements retain their local line numbers. The [predicate reader](../predicate_terms/README.md)
resolves the expressions used at those points before the join.

* `special` requires the allowed vector lengths, the two terminal helper
  effects and the Boolean register setter. It checks the source locations,
  C exit labels and result temporaries.
* `all` checks 3,909 decoders and 11,235 ordered calls. An ordinary event
  cannot follow a call. A selected assertion must precede its own call
  on the same path. The packed insertion case admits eight reachable
  calls from twelve lexical alternatives. The return reader identifies the
  four eliminated calls at sizes 128 and 256.
* `rows` uses the same checks on a smaller ordered prefix, dropping the
  two whole-inventory counts.
* `table` links the resulting events and assertions to the ordered term
  list produced by the [Lean writer](../write_traces/src/main.mkt). Each
  reference is resolved by comparing complete encoded terms.

Run the fixture from the repository root with the matching toolchain.

```sh
sh formal/native/reconciliation/decoder_paths/test.sh
```

The fixture compares ordered rows and canonical event tables against
independently computed bytes. It exercises 19 rejection cases. Use the
[packet commands](../inner-paths.md) for the complete `--run-paths`
replay, including the source controls and the four false Lean statements.
The [independent graph check](../decoder_flow/README.md) examines physical
control flow in a separate pass.
