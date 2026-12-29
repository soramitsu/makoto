# Public writer call domains

Use a Kamotsu built from this checkout and the repository Lean toolchain.

    WRITER_DOMAIN_CHECK_LEAN=1 sh formal/native/release/writer_domains/test.sh

For a matched linked Norito library and Core, run the complete producer.
Supply an earlier domains.json with --replay to check the regenerated report.

    sh formal/native/release/forward_domains.sh \
        --image "$image" --core "$core" --out "$out"

Use `--observe` in place of `--out DIR` to inspect both sites and Lean
source without publishing evidence or invoking Lean.

Makoto enumerates the input axes for each of 16 writer routines. The
[linked driver](../forward_domains.sh) runs the independent span,
array and field interpreters on all 936 combinations. Each observation
records caller, instruction address, destination, frame size, X0 through X3,
tag flag, room comparison, prior events and layout. Pointers carry area,
offset and the borrowed descriptor whose 16 bytes still match. Stack
offsets are relative to the current frame.

The checker verifies descriptor ownership, stack layout, tag guards and
argument forwarding. It then decodes all direct transfers in the linked
code and checks that every handoff has one consistent loan history. Lean
checks the BL opcode and displacement, each private descriptor, the full
UTF-8 input extent and the cursor increment where relevant.

The fixture uses the 2,810-obligation Norito source built with Makoto
revision 3c40b9a8. Its seven targets and 55 distinct observations recover
the same 18 sites and Lean source as the complete 153-routine table. The
test holds those observations fixed while editing each of 663 words.
Both projections rejected 18 changes and generated matching changed
source for 645. The Lean check requires rejection of a BL replaced by
a B with the same target.

To replay the five linked-image controls, including re-execution of the
independent callers, run this from the repository root. A modified cursor
advance in `put_tagged` fails before the next call. The checked caller
now reports that rejection directly so it retains the expected reason
even when the trace contains no outgoing handoff.

    sh formal/native/release/controls.sh forward "$image" "$core"
