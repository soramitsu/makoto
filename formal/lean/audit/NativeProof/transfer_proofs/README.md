# Table transfer controls

Run `sh formal/lean/audit/NativeProof/transfer_proofs/test.sh` from the
repository root. The fixture checks the exact generated Lean bytes,
including descriptor values beyond 64 bits. It also checks missing
controls, malformed samples, altered grants and missing template slots.

The [transfer audit](../capture_proofs/README.md) supplies records captured in
ordinary or instrumented C runs. The positive module uses all 45 transfers
and 50 releases for each of the System, Reuse and Fresh layouts. For the
first 13 controls the reader finds the single altered record and keeps
the rest of that call's samples. The five C variants have their own
addresses. Corrections come from the matching allocation in that same
execution. Lean checks that each reconstructed row is accepted and its
changed counterpart is rejected.

For a full replay, run `lake env python3 -B audit/NativeProof/kvstore_controls.py --lean`
from `formal/lean` after building the Lean dependencies. Add `--sanitize`
to rebuild the C traces with ASan and UBSan. The fixture by itself checks
source generation only.
