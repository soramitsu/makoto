# Public string frame paths

The native planner selects 32 paths through the public encoder. It combines
the empty, one-, two- and three-byte prefix classes with four alignment
partitions and both schema outcomes. For a rejected schema the pointer
need not designate readable memory. The required writes are exactly the
compact length and the nonempty text. No CRC, header or padding effect
may follow.

The instruction planner expands the extra Darwin descriptor loads,
stack writeback, UDIV and MSUB into actions on the existing symbolic
frame machine. The machine still checks live pointers and registers,
evaluates the source expressions and records branch premises for Lean.
A sampled zero cannot justify discarding a product. At least one operand
must be literally zero.

Run this fixture from the repository root with Kamotsu from this checkout.

```sh
sh formal/native/release/public_frame/test.sh
```

The fixture uses the same 165 linked words as the
[preflight check](../public_preflight/README.md). It checks all 32
partitions, the five mutation proposals, the signed stack offsets and
the distinct 32- and 64-bit arithmetic summaries. It does not run Lean.

The [public library command](../public_library.sh) checks the canonical
Core digest, the public ABI, the three direct calls and the exported entry
address. The Makoto driver generates five edited images, verifies their
rejections and records each path's Lean, DIMACS and LRAT hashes. The
shared [frame interpreter](../../encoder_frames) applies the emitted actions to the
live state and runs the proof tools. Omit the final argument pair to
produce fresh LRAT refutations. Use `--jobs N` for 1 to 32 workers.

```sh
sh formal/native/release/public_library.sh \
    --image "$library" --core "$core" --out "$work" --replay-frame "$archive/frame"
```

On the newer library identified in the preflight check, all 32 generated
propositions, visited instruction sets, branch goal counts and call counts
matched the prior observer. The two paths `schema-refused-empty-8` and
`admitted-2byte-16` also reproduced their complete Lean, DIMACS and LRAT
files. The full public command still requires the reviewed Core digest.
