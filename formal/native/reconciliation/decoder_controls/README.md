# Sail and generated C decoder checks

Use Kamotsu built from this checkout. The portable test compares a
two-row projection with saved Lean text and checks the control plan
against observations from the pinned inputs.

```sh
d=formal/native/reconciliation
sh "$d/decoder_controls/test.sh"
```

In the [vector audit environment](../grouped-arm64.md), run

```sh
MAKOTO_TEST_SAIL_SOURCE="$sail" MAKOTO_TEST_SAIL_SNAPSHOT="$work/armv9.c.gz" \
  "$py" -OB "$d/sail_correspondence.py" --controls
```

The [observer](../sail_correspondence.py) checks the Sail and generated
C file identities before extracting both argument lists. The
[Makoto program](src/main.mkt) writes those lists into the six Lean
modules using the original field order and both original encodings.
[SailFields](../SailFields.lean) independently defines the translation
and the statement checked by the Lean kernel.

In the controls, Makoto converts each C shift pair to a start and width
for the argument comparison. It checks 5,761 ordered arguments, the
conditional branch binding and 55 edits to the Sail and C readers.
Four edits must yield a different valid row. The others must fail.
There are also 39 inventory refusals covering the extra predicates
and an incomplete instruction set. These checks exercise the readers.
The kernel replay still needs both rendered tables.
