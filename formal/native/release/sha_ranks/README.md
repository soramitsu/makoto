# Linked SHA execution bounds

These checks concern the number of instructions executed by the linked
routines. They use the library image, its matching Core, and the Lean
toolchain pinned by `formal/lean`. The [driver](../sha_ranks.sh)
reads the image, runs the independent ABI and loan observers, and checks
each generated module with Lean and `leanchecker`. The Makoto observers
bind the linked bytes and imported proof hashes to every projection.
The driver publishes reports only after replay. The [loan driver](../sha_loans.sh)
handles `loans` and `domains`.

| Mode | Checked component |
| --- | --- |
| `rounds` | Backedges and exact instruction counts through RET for both compressors |
| `sha2`, `sha512` | Each compressor separately for independent replay |
| `compose` | A single stream bound from two independent compressor proofs and a byte-loop proof |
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
host=formal/native/release/sha_ranks.sh
loans="$work/domains"
sh "$host" rounds "$image" "$core" "$work/rounds"
sh formal/native/release/sha_loans.sh loans "$image" "$core" "$work/compressor-loans"
sh formal/native/release/sha_loans.sh domains "$image" "$core" "$loans"
sh "$host" loops "$image" "$core" "$work/loops"
sh "$host" stream "$image" "$core" "$work/stream"
sh "$host" finalize "$image" "$core" "$work/finalize"
sh "$host" wide "$image" "$core" "$work/wide" "$work/stream"
sh "$host" entries "$image" "$core" "$work/entries" "$work/stream" "$work/finalize"
sh "$host" digest "$image" "$core" "$work/digest" \
    "$work/stream" "$work/entries" "$work/wide" "$loans"
sh "$host" fixtures "$image" "$core" "$work/fixtures" "$work/entries" "$loans"
sh "$host" closed "$image" "$core" "$work/closed" \
    "$work/stream" "$work/entries" "$work/wide" "$work/digest" "$loans" "$writes" "$work/finalize"
# To transport the previous proof to a new image, supply its matching Core.
sh "$host" rebind "$new_image" "$new_core" "$work/rebound" "$work/stream" "$work/wide"
```

To combine independent compressor runs, reuse the loop directory above.
The driver requires both proofs to name the same library and model and
checks both the source and linked bytes. It also compares identically
named modules before copying them into the output directory.

```sh
sh "$host" sha2 "$image" "$core" "$work/sha2"
sh "$host" sha512 "$image" "$core" "$work/sha512"
sh "$host" compose "$image" "$work/composed" "$work/sha2" "$work/sha512" "$work/loops"
```

The package tests exercise the ten projection modes and 57 refusals,
including inconsistent compressor proofs, changed images and malformed
caller records. They check the exact decimal costs above the 64-bit
range. The full runs additionally compile and replay the proof modules.
