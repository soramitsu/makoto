# Generated C register and dispatch readers

Use Kamotsu built from this checkout. The portable checks cover the source
scanner, literal guards, PC offsets, graph encoding and live trial packets.

```sh
d=formal/native/reconciliation
sh "$d/hidden_sources/test.sh"
sh "$d/hidden_graph/test.sh"
sh "$d/dispatch_planes/test.sh"
sh "$d/vector_hidden.sh" --controls
```

For an archived run, prepare the [grouped ARM64 environment](../grouped-arm64.md#reproduction).
Choose fresh output paths. The archive contains 33 numbered directories
with the PC offsets for each segment.

```sh
sh "$d/vector_hidden.sh" --snapshot "$work/armv9.c.gz" --sail "$sail" \
  --image "$e/niuepay-vector/chain/measure" --segments "$whole/run" \
  --output "$work/hidden"
sh "$d/vector_hidden.sh" --dispatch --snapshot "$work/armv9.c.gz" \
  --support "$work/hidden/registers.json" --output "$work/HiddenDispatchData.lean"
sh "$d/vector_hidden.sh" --controls --snapshot "$work/armv9.c.gz" \
  --runtime "$work/runtime/lib" --gmp "$(brew --prefix gmp)" \
  --image "$e/niuepay-vector/chain/measure"
```

For the live test, `--cached-object "$whole/model/armv9.o.bin"` selects
the authenticated object. Otherwise Clang compiles the authenticated C.

## What the reader checks

* [catalog](src/catalog.mkt) validates 14,632 generated function spans
  and the encoding of 1,391 register declarations. It keeps shadows and
  dead statements, every explicit register address use and helper
  references outside model initialization and teardown.
* [decoders](src/decoders.mkt) reads 2,812 literal guard programs, including
  the extension groups. [hidden_graph](../hidden_graph/README.md) evaluates
  their necessary bits. [selection](src/selection.mkt) compares the 1,036
  ordinary clauses against the Sail mask table. All matching leaves must
  be ordinary. An earlier winning clause cannot eliminate an overlap.
* [trace](src/trace.mkt) checks the complete segment stream in order.
  [support](src/support.mkt) joins the two reachability results and
  retains escaped and helper registers in both. The two generated Lean
  modules must match the archived digests.
* For dispatch, [partition](src/partition.mkt) reclassifies the original
  edges using the three mode gates and selected decoders. The packed
  columns and complete regenerated graph must agree with the saved
  support before [dispatch_planes](../dispatch_planes/README.md) emits
  the third module.

The source scan assumes the pinned layout, faithful C translation,
non-escaping runtime state, disjoint backing storage and defined behavior.
It bounds references to the named register objects. Scratch storage,
runtime state and memory remain separate. Lean independently checks the
projected graph and dispatch claims during the retail proof replay.

## Port qualification

The original C and Sail decoder matched at every function span, register
reference and guard. The full-size comparison used a synthetic stream of
20,069,979 PC visits, 971 sites, 808 distinct words and 65 selected
decoders. The live comparison used a synthetic 96-step caller and a
locally compiled model object. Only disposable builds accepted the
fixture digests. The historical image, offset stream, original object
and original response digest still require the retained archive.
