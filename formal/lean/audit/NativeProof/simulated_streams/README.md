# Check the table interpreter's five output streams

The [native reader](src/main.mkt) reconstructs each destination's
pending text across calls. It records the destination of every byte
and appends a tagged line only when the write ends in a line feed.
It rejects unfinished lines. This keeps the order of writes inside a
line observable, even when two executions finish the same lines.

The [interpreter driver](../local_c_preservation.sh) collects five
logical files and serializes its operations using the submission
header with descriptor zero. A simulated write has no readback.
The [stdio recipe](../submission_plan/README.md) independently checks
the primitive, boundary and bytes for each destination. The line and
byte schedules use the same readers as the actual C process.

For each process the driver regenerates the [independent indexes](../local_origins/README.md).
The reader compares the lookup trace, bounds tests and their order,
timeline, short-circuit predicates and their positions, lookup phases,
and marker sequence. It returns coverage counts after those comparisons.
The C and simulated processes use their own addresses throughout.

From `formal/lean`, use a Kamotsu built from this checkout, Clang, and
the [exported history](../payload_trace/README.md).

```sh
a=audit/NativeProof
bash "$a/simulated_streams/test.sh"
bash "$a/local_c_preservation.sh" --history history
bash "$a/local_c_preservation.sh" --history history --sanitize --reverse
bash "$a/local_c_preservation.sh" --history history --reuse
bash "$a/local_c_preservation.sh" --history history --sanitize --reverse --reuse
```

Each run compares the plain and observed evaluations, the live and
simulated streams, and 26 controls. The [interpreter](../table_machine/README.md)
runs in Makoto over Clang's trees. The live programs run separately.
