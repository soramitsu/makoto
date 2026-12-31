# External RAM on the concrete execution corpus

The [byte recorder](ram_trials/src/runtime.mkt) and [Lean replay](ram_trials/src/main.mkt)
cover external byte RAM in the repaired policy build. This evidence
covers the accessed addresses, the order of accesses and their byte
values. It does not cover tag storage or the full memory subsystem.

## Reproduce

The [offline fixtures](ram_trials/README.md) need only the paired Makoto
tools and `jq`. To check the complete archive, set `KAMOTSU` to an absolute
path to Kamotsu built from this checkout, unpack the concrete packet
and run from the repository root

```sh
d=formal/native/reconciliation
q=target/services-02/qualification-concrete-20261222
ram="$q/ram"
PYTHON=python3.12 sh "$d/concrete_replay.sh" --run-ram --memory "$ram/memory.txt" --archive "$ram"
```

The [full execution replay](concrete_replay.sh) checks the native
`c-memory.txt` against the independently computed Sail transactions.
Use that C log as `--memory` to bind a separate replay to this packet.
The SHA-256 digest of the qualified log is
`bc28e7f5f81cd7fb2b468f2298a09c1bc1c465d4dd0acb43bfde4e040b6ae48c`.
Offline checks replay each sparse memory, regenerate the compressed
events, negative cases and Lean sources, validate the saved dependency
lists, then compare all files against the report. To rerun Lean and
`leanchecker`, set `leanbin` to their Lean 4.30.0 directory and run

```sh
work=$(mktemp -d)
PYTHON=python3.12 sh "$d/concrete_replay.sh" --run-ram --memory "$ram/memory.txt" \
  --lean-bin "$leanbin" --out "$work/ram"
```

The report digest is
`65b7d551a2fcab28ec840eb899ae48909f8bf4381671d04bf2de09a4d60ed13c`.
Five modules audit 28 declarations. The executable rejects ten edits to
the observed log, covering wrong addresses, opcodes, values, reversed
read and write order, removed and duplicated events, missing rows and
trailing bytes. Lean also rejects twelve false claims. A separate
executable case starts with nonzero RAM and writes four bytes across
the end of the 64-bit address space. It checks read-after-write order,
both read implementations, the untouched neighbor and a wrong read.

## Native evidence

The recorder links the original object and unmodified driver with
wrappers around the two definitions of `read_mem` and `write_mem` in
the authenticated `rts.c`. Before wrapping, the recorder checks the
complete bodies of `write_ram`, `fast_read_ram` and `read_ram` against
the modeled loop forms. It verifies the fixed-width fast path cutoff
and rejects six edits to directions, masks, shifts, offsets and bounds.
The driver flushes each row header before
forking the child and waits for that child before issuing another.
The recorder uses the file length at each access to recover the row,
requiring an exact match with the end of the expected header. A byte
access at an unrecognized offset fails the check. The instrumented
program must produce exactly the original endpoint file, including
all 8,360 child statuses. Duplicate executions must agree on every
RAM event.

Each retained row begins with its ordinal and event count. Each event
gives the operation `R` or `W`, then decimal address and byte. Each
child starts with fresh zero-filled RAM. Of 4,180 rows, 347 read only,
144 write only, 22 read before writing, and 3,667 have no byte accesses.
There are 3,878 reads and 4,788 writes, including 1,121 nonzero writes.
All measured reads returned zero. The longest row has 1,024 accesses.

## Proofs and scope

* [Byte semantics](ConcreteRam.lean) defines functional memory and
  proves equivalence of the executable replay with an inductive
  read/write relation. Access offsets wrap modulo 2⁶⁴. Distinct offsets
  below 2⁶⁴ have distinct addresses even when an access spans zero.
* [Read semantics](ConcreteRamRead.lean) proves the exact descending
  event sequence and little-endian value of a shift-and-add loop,
  including the initial accumulator. The 64-bit fast loop agrees with
  the unbounded arithmetic for at most eight bytes.
* [Write semantics](ConcreteRamWrite.lean) proves the ascending event
  sequence of a low-byte-first loop, preservation outside the touched
  range, and the value at every reached byte for lengths up to 2⁶⁴.
  Reading back returns the stored integer modulo 256 raised to the
  byte count. A fitting input round-trips exactly. These proofs
  quantify over arbitrary initial RAM.
* [Span semantics](ConcreteRamBlocks.lean) groups consecutive ascending
  writes or descending reads. The 1,742 runs are a compression of
  byte events. No original helper call boundaries are inferred. The
  generated `ConcreteRamRows` module checks the observed ordering
  condition with kernel reduction and proves `allReplayed` for every
  table index. The [Lean executable](ConcreteRamRunner.lean) expands
  the encoded observations and separately computes the modeled events,
  checks each replay and compares the complete canonical byte log.

The loop proofs concern the mathematical semantics of the two runtime
algorithms. The correspondence of those definitions to C, allocation
success, the runtime's block representation, GMP and the recorder
remain trusted. The finite log does not establish execution equivalence
for unobserved programs or states.
