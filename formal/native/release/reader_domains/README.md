# Linked reader call domains

Run the linked fixtures with Kamotsu built from this checkout and the
repository Lean toolchain on PATH.

    READER_DOMAIN_CHECK_LEAN=1 sh formal/native/release/reader_domains/test.sh

To check the linked collection, tagged and span readers together, run

```sh
release=formal/native/release
sh "$release/reader_entries/test.sh"
sh "$release/reader_observations.sh" --image "$IMAGE" --core "$CORE" --out "$OUT"
sh "$release/reader_observations.sh" --image "$IMAGE" --core "$CORE" --out "$RECHECK" \
    --replay "$OUT/reader-domains/domains.json"
```

The [driver](../reader_observations.sh) submits the same twelve walks to
the return theorem generators and the domain checker. It compares the
regenerated manifest to the supplied JSON on replay. The
[full container check](../container_entries/README.md) additionally
checks every callee and all seven groups in dependency order.

[The entry checker](../reader_entries/src/main.mkt) collects observations from the
[reader interpreter](../reader_calls/) immediately before each callee changes
the state.
The checker receives the image and canonical Core digests, an ordered list of
routine names, base addresses and cumulative byte lengths, the concatenated
little-endian code, and the [Lean definitions](../container_domains.lean.inc).
The 20 entries in each observation record the following facts.

* Entries 0–6 give caller, relative PC, destination, frame size, descriptor
  area, private offset and equality with the borrowed descriptor.
* Entries 7–11 give hidden result area and offset, layout, and the two cursor
  registers.
* Entries 12–19 give the second-field checks, the tag bounds, and the span
  success, room and event history used before calling the UTF-8 validator.

Makoto validates these facts and rescans all linked branches. Only the three
unobserved fixture sites in the collection example are excluded. The host
checks replay against the regenerated manifest and compiles the Lean source.

The fixture comes from the linked 2,810-obligation Norito source built with
Makoto revision 3c40b9a8. It retains the 17 relevant routine names and 36
distinct observations. The manifest, Lean source and compiled module for
all 153 routines matched the original proof run. The reduced fixture gives
the same manifest and source. Across the 815 one-bit edits, 31 projections
were rejected, 73 were unchanged and 711 changed. The test checks the whole
stream, including the changed projections. With Lean enabled, it also checks
the original module and requires rejection of the changed frame instruction.
