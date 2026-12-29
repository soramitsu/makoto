# Linked SHA execution bounds

These checks concern the number of instructions executed by the linked
routines. They use the library image, its matching Core, and the Lean
toolchain pinned by `formal/lean`. The [host](../sha_stream_bounds.py)
reads the image, runs the independent ABI and loan observers, and checks
each generated Lean module with Lean and leanchecker. Makoto computes the
candidate bounds and generates the statements, negative controls and
reports.

| Mode | Checked component |
| --- | --- |
| `rounds` | Backedges and exact instruction counts through RET for both compressors |
| `loans` | [Private stack arguments](../sha_loans/README.md) at every linked compressor call |
| `loops` | All production byte loops and the eight fixed-limit fixture loops |
| `stream` | The rounds and loops checks and the caller bound including linked compressor calls |
| `domains` | [Call domains](../sha_loans/README.md) at each finalizer, digest and schema-hash call |
| `finalize` | Both SHA-256 compressor calls and every control transfer outside those calls |
| `wide` | SHA-512 finalization, including both compressor calls, the two output loops and guard failure |
| `rebind` | Transport of an earlier SHA-512 finalizer proof after decoding the new finalizer and compressor |
| `entries` | SHA-2 and SHA-512 updates, SHA-224 and SHA-256 digests, the schema hash and the optional prefix update |
| `digest` | SHA-512 digest with all four finalizer tags and the symbolic output capacity |
| `fixtures` | The SHA-224 and schema-boundary fixtures, with the matching digest proofs and loan clauses |
| `closed` | Four closed Unit fixtures, including eight count-up loops, private stores and every reached compressor, finalizer and digest |

The finalizer, entry and fixture proofs use a reverse topological traversal in
discovery order. A normal branch pays the larger successor bound. A
returning call pays for the callee and the continuation. Each proof
checks the decoded control transfers against the corresponding words. A
fixture also checks the child code, attaches the original domain theorem
to each site and uses the full 128-bit cost.

For a complete entry, the generator finds the zero-count branch and any
earlier register copy. It replaces the byte loop and its header with one
edge charged for the maximum unsigned 64-bit byte count. A branch into
the middle of this interval invalidates the projection. Lean checks the
header, loop, compressor and finalizer against the imported proofs. The
SHA-512 digest also requires a unique typed finalizer call at the actual
linked call address.

For each closed fixture the host observes register and memory execution
with the independent SHA interpreter. Makoto checks the closed function
signature and return value, matches every group of stores to the private
memory proof, reconstructs each counted loop and ranks the remaining
calls and branches. A changed seed, missing loan or side entry into a loop
prevents replay.

For SHA-512 finalization, Makoto independently decodes the control
transfers, recomputes the address of the width table and checks the
paths observed by the full register and memory interpreter. Each of four
tags has one wrong-capacity case and 128 valid length residues. The
fresh proof includes 48 control cases and a changed branch that can no
longer reach the return. Transport requires the archived proof, control
modules and compressor modules to match their recorded hashes.

Run the small renderer tests with a Kamotsu built from this checkout.

```sh
sh formal/native/release/sha_ranks/test.sh
sh formal/native/release/sha_loans/test.sh
```

For the full checks, use disposable output directories. Set `writes`
to the `sha-fixture-writes` directory produced by the library progress
run on the same image.

```sh
host=formal/native/release/sha_stream_bounds.py
loans="$work/domains"
python3 -B "$host" "$image" "$core" "$work/rounds" --mode rounds
python3 -B "$host" "$image" "$core" "$work/compressor-loans" --mode loans
python3 -B "$host" "$image" "$core" "$loans" --mode domains
python3 -B "$host" "$image" "$core" "$work/loops" --mode loops
python3 -B "$host" "$image" "$core" "$work/stream"
python3 -B "$host" "$image" "$core" "$work/finalize" --mode finalize
python3 -B "$host" "$image" "$core" "$work/wide" --mode wide --compressor "$work/stream"
python3 -B "$host" "$image" "$core" "$work/entries" --mode entries \
    --streams "$work/stream" --finalizer "$work/finalize"
python3 -B "$host" "$image" "$core" "$work/digest" --mode digest \
    --streams "$work/stream" --entries "$work/entries" --finalizer "$work/wide" --loans "$loans"
python3 -B "$host" "$image" "$core" "$work/fixtures" --mode fixtures \
    --digests "$work/entries" --loans "$loans"
python3 -B "$host" "$image" "$core" "$work/closed" --mode closed \
    --streams "$work/stream" --entries "$work/entries" --small "$work/finalize" \
    --finalizer "$work/wide" --digests "$work/digest" --loans "$loans" --fixtures "$writes"
# To reuse the earlier proof on another image, supply its matching Core.
python3 -B "$host" "$new_image" "$new_core" "$work/rebound" --mode rebind \
    --previous "$work/wide" --compressor "$work/stream"
```

The small test checks generated source and reports, including exact
decimal costs above the 64-bit range. The full runs additionally compile
and replay the proof modules.
