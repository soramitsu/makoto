# Decoder observations

The [Makoto checker](src/main.mkt) binds architectural reads, constrained
choices and the MOPS gate to the [ordered decoder paths](../inner-paths.md).

* `getters` matches six [named fields](fields.json) in the Sail register
  definitions with their one-bit extraction, return temporary and exit
  labels in C.
* `choices` checks the constrained-choice body, the default
  `Constraint_NONE` reply for seven tags and the initializers for EL0
  through EL3. The host checks the enum order against the emitted model.
* `gate` parses the three source predicates and matches each with its
  resolved C branch, throw payload and source span. The C read history
  comes from [the predicate reader](../predicate_terms/README.md), and
  [the transfer checker](../decoder_exits/README.md) supplies the exits.
  The separate `predicate` command also handles the Boolean and register
  expressions used in the transactional permission cases.
* `summary` binds 71 direct wrapper reads to the checked feature inventory,
  counts the 40 uses of the MOPS gate and lists the remaining reads and
  helper calls. `render` emits the [Lean module](ObservationRows.lean.in)
  in encounter order, retaining repeated feature indices.

Run the synthetic fixture and failure cases from the repository root.

```sh
sh formal/native/reconciliation/observations/test.sh
```

Use the [full replay instructions](../inner-paths.md) for the pinned ARM
inputs and the `--run-observe` stage. The fixture covers the table formats
and checks without identifying an archived release.
