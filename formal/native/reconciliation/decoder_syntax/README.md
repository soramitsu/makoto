# Decoder branch histories

The [Makoto reader](src/main.mkt) processes one JSON string per line. It
starts a new stack for each decoder and returns one JSON result per input
line. It buffers the batch until every input passes. The [packet reader](../operand_proofs.py)
keeps the original Sail and C texts for the exit and location audits.

* `normal` folds the Sail list patterns, tuple bindings, conditional
  constants and floating point annotations used by this decoder set.
  The [event reader](../inner_events/README.md) marks early effects on
  the resulting lines.
* `sail` returns the normalized text and a map from binding names to
  ordered writes. The entry `#calls` records execution calls. Each
  row has the form `[guards,site,expression]`. Conditional initializers
  contribute separate alternatives at the same site. A match arm carries
  the misses of all earlier arms, including arms with no body.
* `expand` strips generated comments and places each C statement and
  brace on a separate line. The [exit reader](../decoder_exits/README.md)
  uses this view to check transfers.
* `prepare` first folds the two generated case tests into explicit
  `@unless` lines, then expands the C text.
* `c` returns the prepared text and a guard sequence for every statement.
  The failure jump must land on its own case label, and the success jump
  must close that block. At the finish label every declared case must
  have been consumed in order. Misses stay local to sibling cases.

A guard is `[test,site,polarity]`. Sites count from zero within the
corresponding normalized text. The two scans are independent. The
[predicate reader](../predicate_terms/README.md) resolves the operands
and checks agreement at each paired site.

Run the fixture at the repository root with jq and a checkout build of
Kamotsu and makotoc.

```sh
sh formal/native/reconciliation/decoder_syntax/test.sh
```

The fixture checks normalization, nested initializers, tuple writes,
skipped cases, both C test forms, exception transfers and 29 rejected
inputs. For the pinned corpus, follow the [inner replay](../inner-paths.md#reproduction)
and the [write replay](../execution-writes.md#reproduction).
