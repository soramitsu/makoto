# Language tag source checks

The manifest and source pair of `libraries/language_tags` match the
standalone kit and the input pinned by `toolchain/maintainer/locale-test.sh`.
The pin excludes the unrelated conformance harness and the notes.

`source-model-v7` uses coverage profile 174 and the proof methods of
model v6 plus the array and width checks in [the linked regression](SIZES.md).
It checks byte slice views in contracts, compares signed
32-bit values as integers in their machine domain and keeps the full
machine bound on slice lengths. A shared borrow of a byte string declared
as a constant contributes the literal in the callee contract. The operand
keeps its source identity without a fresh temporary. A record constant
with a field label shadowing a local must have only literal field values.

The unmodified program has 399 statements and no model weakenings. The
false pin flips the first example of `eq_ignore_case`, which compares
the bytes for `en` ignoring ASCII case. Its current proof is retried with
the changed source digest, archive digests, base identity and goal
identities. A second negative control changes `quirk` to return -1 on
the five rounding boundaries.

~~~sh
PATH=/usr/bin:/bin sh toolchain/source-model-v7-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" full
~~~
