# Linked field instruction traces

This is the independent ARM64 interpreter for the signed field backpatch
loop. [field_paths](../field_paths) supplies the 48 cursor and width
classes. For each class a concrete witness selects the path. The
interpreter keeps the symbolic terms for the descriptor, cursor, child
length and limit, records the conditions at each branch and checks the
order of the overlapping move and the prefix stores. The generated Lean
goals cover the class hypotheses. The witness alone cannot establish them.

Run these commands from the repository root with a Kamotsu built from
this checkout and Lean 4.30 on the executable path.

```sh
sh formal/native/release/field_trace/test.sh
sh formal/native/release/fields.sh --progress "$IMAGE" "$CORE" "$PAYLOAD"
sh formal/native/release/fields.sh --encoder "$PAYLOAD" "$IMAGE" "$CORE" "$WRAPPER"
sh formal/native/release/fields.sh --effects "$IMAGE" "$CORE" "$EFFECTS"
sh formal/native/release/fields.sh --checked "$CHECKED_IMAGE" "$CORE" "$CHECKED"
```

The test accepts optional paths to prebuilt `field_trace`, `field_paths`
and `checked_calls` programs in that order. It uses the original
[signed observations](../field_paths/effects.json) to compare the
guards, store sites, cumulative visited offsets and the cost of each
path. The signed routine reaches 105 of its 145 words. The two encoder
wrappers cover all 57 and 29 words in their respective 48 states. The
test changes seven payload instructions, the mark check and the seal
sentinel. It also exercises truncated and duplicate wrapper offsets, a
missing import, a truncated catalogue and an extra argument.

The image commands extract the linked code with `image ranges` and
`core_tables select`. They use the [checked field
pin](../../checked_buffers/fields.json), the resolved import stubs from
`image linkage` and the independently checked caller transitions.
`--progress` and `--encoder` compile and replay the [progress
proofs](../field_paths/README.md). `--effects` also checks the
[prefix writer pin](prefix.json), compiles the overlap and wrapper
proofs and writes `mutations.json` after all nine edits fail. The move
assumes Darwin libc preserves the source snapshot over the overlapping
ranges. The separate `--checked` command uses the [checked
blocks](../../checked_buffers) where the wrapper calls a shared prefix
writer. Optimized libraries with inlined prefix stores require the
release observer.

For the slot and memory checks, `field_trace observe META BODY CASES`
reads the linked PC and imports, little-endian instructions and the
local catalogue from `field_paths cases`. It returns guards, progress
rows, visited offsets and stores. `field_trace widths` supplies the same
ten width lemmas and totality theorem to the prefix writer and field
proofs. These internal commands consume observations from the local
tools. They do not check an image identity or replay Lean on their own.
