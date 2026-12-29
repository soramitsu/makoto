# Caller pieces from the recorded Sail stream

Use Kamotsu built from this checkout. The portable fixture needs only
the compiler and shell utilities. The second command runs the host
archive controls in the [vector audit environment](../grouped-arm64.md).

```sh
d=formal/native/reconciliation
sh "$d/entry_pieces/test.sh"
"$py" -OB "$d/step_replay.py" --controls
```

Set `MAKOTO_TEST_STEP_RUN` to the frozen recording to include the 96
opening packets and all 17 caller pieces. The complete
[`--correspondence` run](../grouped-arm64.md) checks the emitted modules
in Lean with the pinned boot request, PC lists and checkpoint files.

The [Makoto reader](src/main.mkt) takes each PC file size and walks
20,069,979 packet headers with a 32 KiB buffer. It uses the intervening
16 vector pieces only for framing. The independent execution replay
validates their contents. For the even pieces it reads the packet
fields, restores the opening flag nibble and the 128-bit vector slots,
and renders the complete checkpoint, schedule and negative controls.
The first piece starts from the original boot image. The rest start
from the previous piece's recorded exit. The heap prefix observer
also reads the packet literals for the first 96 instructions.

The portable test uses a sparse stream of header-only records to check
framing and separate bounded records to check the opening and closing
Lean text against the former renderer. The saved observations are from
synthetic packets on the original PC schedule. They exercise all six
coverage counters. The fixture supplies no historical execution evidence.
