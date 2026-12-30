# Linked prefix readers, writers and bulk calls

Run the normal-return composition with the
repository Lean toolchain and a Kamotsu built from this checkout.

```sh
release=formal/native/release
sh "$release/container_entries/test.sh"
sh "$release/reader_entries/test.sh"
sh "$release/effect_groups/test.sh"
printf '%s\n' '["simdutf8::valid_utf8"]' >"$AVAILABLE"
sh "$release/containers.sh" --all "$AVAILABLE" --image "$IMAGE" --core "$CORE" --out "$OUT"
sh "$release/containers.sh" --all "$AVAILABLE" --image "$IMAGE" --core "$CORE" --out "$RECHECK" \
    --replay "$OUT/reader-domains/domains.json"
```

The composition caller supplies a JSON array of already established
entries. The example assumes the UTF-8 validator. Supply its proof
independently when qualifying a release. The [group checker](../effect_groups/README.md)
scans the linked words and requires 39 distinct entries in seven
groups. The driver publishes the proof directories only after all
groups and the [reader-domain proof](../reader_domains/README.md) pass.

To replay one prefix family separately, use its own output directory.

```sh
for family in writers readers bulk; do
    sh "$release/containers.sh" "--$family" --image "$IMAGE" --core "$CORE" --out "$OUT/$family"
done
```

The [driver](../containers.sh) uses checked Core selections to obtain
the linked instructions and calls the independent path interpreters.
Each single-family command prints instruction counts in dependency order after Lean compilation
and object replay.

* The seven [prefix writers](../prefix_writers/README.md) retain their
  Core declaration order. Their path lemmas follow the width partition.
* The [reader](../prefix_paths/README.md) binds the get-prefix routine
  and both public tail calls to the [selected fragment](readers.json).
  The linked example visits 110 decoder words and three words per tail.
* The [bulk calls](../span_paths/README.md) reuse the
  [prefix-store selections](../prefix_entries/prepare.sh) and verify
  each BL against the named memcpy imports. The field buffer, length
  writer and span selections must agree on the two linked IDs. The
  linked example visits 92 payload words and 104 Text words.

The small fixture permutes the virtual addresses, file offsets and
selection order. It checks the exact submitted word lists and rejects
missing functions, invalid spans and incomplete observation packets.
