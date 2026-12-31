# States of the retail call

The Sail replay splits the retail call into 33 segments: 17 pieces of the
caller and the 16 batches between them. This package proposes the state at
each boundary from one Unicorn run and prepares the replay of every
segment. [vector_segmented.sh](../vector_segmented.sh) runs the replay. The
package makes the same observations as `vector_segments.py`, which other
Python drivers still import.

The states are untrusted. A segment counts only after the Sail model
reaches the same registers and bytes, which `segment_replay` compares.

```sh
sh formal/native/reconciliation/segment_trial/run.sh \
    --sdk PATH/TO/unicorn --image PATH/TO/chain/measure --output NEW-DIR
```

`run.sh` checks the link and the fixture against their pins, runs the call
and checks all 33 transitions. The new directory holds the image, the eight
columns, the 17 ledgers, the 34 states and the accesses of every segment.
Set `MAKOTO_DRIVER` to the self-hosted driver and `KAMOTSU` to a Kamotsu
from this checkout, which builds `vector_checks` and `retail_link`. You can
also name finished builds in `SEGMENT_TRIAL`, `VECTOR_CHECKS`,
`VECTOR_TRIALS` and `RETAIL_LINK`.

[The program](src/main.mkt) states what the run may do:

* `setup` writes the memory map, the first state and, for each segment, the
  objects it may read or write. The linked image is in the list without
  either permission, because code is only fetched.
* `follow` checks one transition: the address, the stack pointer, the row
  count, the ledger, the caller frame and the published result.
* `entry` passes a batch entry to the descriptor check of `retail_link`.
* `schedule` checks the predicted trace, and `step` selects one segment.
* `bank`, `spans`, `lengths`, `objects` and `parts` are the inputs of
  `segment_replay request` and `memory_footprint response`.
* `boot` is the layout of the memory image for the uninterrupted run, and
  `slice` copies a part of a file.
* `actual`, `post`, `accesses`, `record` and `document` turn an accepted
  reply into the record that `segment_replay join` connects.

[The controls](controls.sh) belong to `vector_segmented.sh --controls`.
Their inputs come from `opening`, `publication` and `probe`, which writes
seven small programs for the host. A control counts a refusal only if the
checker itself refused. [segment_host.sh](../segment_host.sh) gives that case
status 3. A failed copy, a missing or killed checker, a checker that prints
nothing and a program past its time limit end the controls with an error.
`SAIL_ADAPTER_SECONDS` sets the limit of the packet controls, 120 seconds by
default.

[The host](observe.c) is an adapter for the C API of Unicorn. It records
states and byte masks. An access outside the list ends it with status 3, and
no later state is written. It decides nothing else.

Run `sh formal/native/reconciliation/segment_trial/test.sh` with
`MAKOTO_DRIVER` set, or pass a finished build. The expected states and
digests come from the Python observer on a [synthetic caller](fixtures/retail.s).
With `UNICORN_SDK` and `VECTOR_TRIALS` the test repeats the emulator run.
