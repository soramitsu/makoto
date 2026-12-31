# Native retail comparison after Arm Sail regeneration

[regenerated_run.sh](regenerated_run.sh) runs the pinned retail link as data
inside the compiled Arm emulator. It accepts the historical C snapshot with
Sail 0.17.1, or the independently regenerated C with Sail 0.19. It pins each
model and its matching runtime by SHA-256. The generated model is compiled as
a separate translation unit with `-O0 -Dmain=armv9main`. A temporary runtime
copy wraps the two byte primitives to record reads and stores. The observation
adapter uses the model's own step function.

## Measured comparison

The historical snapshot and the regenerated C each completed an uninterrupted
run and a 33-process segmented run. Each covered 20,069,979 instructions.
All 1,303,714,456 bytes of instruction records matched, as did the visible
state, accessed bytes and all 44 control measurements.
The 96-byte result has SHA-256
`66a7bcec79e9e38a82302f156ae1e215bceede3b21f9340c361c49dacf31e72a`.
Both releases produced the same adapter register declarations and the same
branch type enumeration. The C files themselves have different digests.

| Model | Generated C SHA-256 | Compiled model object SHA-256 |
|---|---|---|
| Snapshot | `d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa` | `3ce897f413404b580ddac980f4cca91d20a02844a4e4c1e732bcde0dccd21f1f` |
| Regenerated | `ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748` | `52a08918ca7be01d4b5d84300778d276e74c75b5e55900aa24976f8e76798d60` |

The branch kind differs at **20,068,072 of 20,069,980 uninterrupted samples**
and at 20,068,840 of 20,070,012 raw segmented samples. Taken and both
validity bits match throughout. The historical model leaves the hint at
DIRCALL. The new one opens with RESET and records RET on the final
transfer. The instruction schedule has 49 taken calls, 131,665 other
taken direct transfers and 50 returns. A hint can persist over many
fallthroughs, so a sample count differs from a transfer count.

| Model | Opening byte | Final byte | Uninterrupted branch bytes SHA-256 |
|---|---:|---:|---|
| Snapshot | 8 | 8 | `e13e1a3c44b5394c39e1a146c1471d0c5f91d11bb89e39d70c1e6f5c661c2999` |
| Regenerated | 11 | 10 | `5e7f4bbea8a2c34300ae347483054b2871ab23a5fffeb8bd8ccf75408d463671` |

The reconstructed stream for each model matched its actual uninterrupted
observations byte for byte. Both reconstructions remove 32 duplicate
openings. On the regenerated model, the splice also corrects 800
fallthrough kinds. On the snapshot, all fallthrough kinds remain unchanged.

## Reproduction

Run from the repository root on a little-endian ARM64 Mac with Apple Clang,
GMP using 64-bit limbs and zlib. The measured environment used Apple Clang
21.0.0, GMP 6.3.0 and Unicorn 2.1.4. The driver also needs jq, Kamotsu
and the self-hosted package driver in `MAKOTO_DRIVER`. It takes built
readers from the folder `PROOF_READERS`. Put the platform compiler first on
`PATH`. Set `UNICORN_SDK` to the Unicorn directory that contains
`include/unicorn` and `lib`, or pass it with `--unicorn-sdk`. Set `build`
to the completed output of [regenerate_sail.sh](regenerate_sail.sh). Set `snapshot` to the
pinned historical `armv9.c.gz` and `runtime0171` to the extracted
`sail-0.17.1/lib` directory. Check the
[Makoto branch decoder](regenerated_branches/README.md) and the
[record readers](run_records/README.md) with the local Kamotsu build
before recording either model.

```sh
d=formal/native/reconciliation
e=target/services-02
work=$(mktemp -d)
gmp=$(brew --prefix gmp)
sh "$d/regenerated_branches/test.sh"
sh "$d/regenerated_run.sh" --controls
sh "$d/regenerated_run.sh" --evidence "$e" --profile snapshot \
  --mode tail --model "$snapshot" --runtime "$runtime0171" \
  --gmp "$gmp" --out "$work/snapshot"
sh "$d/regenerated_run.sh" --evidence "$e" --profile regenerated \
  --mode tail --model "$build/arm-v9.4-a/c/armv9.c" --runtime "$build/lib" \
  --gmp "$gmp" --out "$work/regenerated"
```

Use separate output directories for the four complete recordings.
The two modes in each profile can share the identical unmodified model
object. The following commands rebuild it for each run.

```sh
sh "$d/regenerated_run.sh" --evidence "$e" --profile snapshot \
  --mode segments --jobs 2 --model "$snapshot" --runtime "$runtime0171" \
  --gmp "$gmp" --out "$work/snapshot-segments"
sh "$d/regenerated_run.sh" --evidence "$e" --profile snapshot \
  --mode continuous --model "$snapshot" --runtime "$runtime0171" \
  --gmp "$gmp" --out "$work/snapshot-continuous"
sh "$d/regenerated_run.sh" --evidence "$e" --profile regenerated \
  --mode segments --jobs 3 --model "$build/arm-v9.4-a/c/armv9.c" \
  --runtime "$build/lib" --gmp "$gmp" --out "$work/segments"
sh "$d/regenerated_run.sh" --evidence "$e" --profile regenerated \
  --mode continuous --model "$build/arm-v9.4-a/c/armv9.c" \
  --runtime "$build/lib" --gmp "$gmp" --out "$work/continuous"
sh "$d/regenerated_run.sh" --compare --evidence "$e" --archive "$work" \
  --out "$work/comparison.json"
```

An existing recording can be checked as data with the same evidence root.
The archive checker re-creates the report and requires the exact canonical
bytes. It never executes an archived emulator. The file `build.json` lists
input, object and executable digests for provenance. Rebuilding from the
source inputs and executing again is needed to reproduce a native observation.

```sh
sh "$d/regenerated_run.sh" --evidence "$e" --profile snapshot \
  --mode tail --archive "$work/snapshot"
sh "$d/regenerated_run.sh" --evidence "$e" --profile regenerated \
  --mode tail --archive "$work/regenerated"
sh "$d/regenerated_run.sh" --compare --evidence "$e" --archive "$work" \
  --check "$work/comparison.json"
```

The verifier needs the following original evidence under `$e`.

* `niuepay-vector/chain/measure` and `niuepay-vector-rebuild/chain/measure`
  supply the pinned linked programs. The checker recomputes the instruction
  schedule, source ledger, Unicorn states and memory access predictions.
* `niuepay-machine/continuous/{checked.json,run}` supplies the earlier
  uninterrupted state, PC and memory reference. The recorded report has
  SHA-256 `def1dc60e92ac77e6f5ddc23687cd6d5e4e20e8e9d28f689477fe593ea584d50`.
  The older register-dependency analysis belongs only to that object graph.
* `niuepay-machine/retail-steps/run/instructions.bin` supplies the original
  contiguous 1,303,714,456-byte instruction packet stream with SHA-256
  `365bb50d3349777e42fa3f2c55e4c2510e9e90604680e1ef13b5c2563db6fd27`.
  The full digest is checked even for a subset. The reference packets never
  determine the native child's next instruction.

## Scope of each run

| Mode | Native starts | Instructions covered | Inputs |
|---|---:|---:|---|
| `callers` | 17 | 1,472 | All even-numbered segments |
| `tail` | 18 | 342,527 | The callers and the final 16,975-row batch |
| `segments` | 33 | 20,069,979 | All callers and all 16 batches |
| `continuous` | 1 | 20,069,979 | Single complete boot image |

In the first three modes each process receives its own entry PC, visible
bank and memory objects from the independent replay. The other model state
is freshly initialized each time. Only `continuous` runs all instructions
without a restart. It takes `--jobs 1` and writes one continuous packet stream.

For each measured segment the checker requires byte equality of `out`,
`pc.bin` and `memory.bin` with the original run, then validates the boundary
state, access counts and touched-byte masks against the independent schedule.
It checks `bank.bin` for the opening PC and all 97 visible 64-bit words.
These comprise 31 integer registers, SP, NZCV and both halves of the low
128 bits of all 32 vector registers. Every instruction packet retains the
next PC, four fetch bytes, ordered descriptor, fetch and data events,
transfer direction, addresses, values and the sparse register differences.
The checker compares every byte of each covered packet. It also requires
the expected 44 control observations at entry and zero deviations at every
sample. The last process returns to `0x340000000` and its 96-byte result
must match the pinned reference.

## Branch samples

[regenerated_run.h](regenerated_run.h) emits one byte after initialization
and one after each instruction. Bits 0 through 2 encode DIRCALL, DIR, RET,
RESET or UNKNOWN as 0 through 4. Bits 3, 4 and 5 encode taken, SPE previous
valid and last-branch valid. The PC comes from the opening bank or the next
PC in the matching instruction packet. The checker independently derives
the expected branch stream from the pinned instruction bytes and PC
schedule. An ambiguous conditional target, an unrecognized transfer or
any unexpected bit fails the comparison.

[BranchWire.lean](BranchWire.lean) proves exact decoding and uniqueness of
the accepted PC and byte stream in the projected operand semantics.
[BranchSegments.lean](BranchSegments.lean) proves both directions of the
relation between a single run and a partition into independently reset
chunks. The chunks share the flat state at each boundary. For a matched
pair of newer models, `BranchSegments.fixed` gives the same unique local
streams for the 33 actual instruction counts. The spliced wire has
20,069,980 samples, starting with RESET and taken (11) and ending at the
return PC with RET and taken (10). The two proofs are included in
[the branch proof replay](regenerated_replay.sh).

The regenerated `segments` report keeps the raw process observations
separate from `derived_splice`. The latter drops duplicate openings and
carries the preceding kind across a fallthrough, converting RESET to
UNKNOWN as the model does. Taken samples retain their actual local byte.
The checker compares the result to the branch prediction for the unbroken
schedule and checks the partition against the pinned Lean source.

Other replays can source the [model functions](model_probe.sh). The file only
defines functions. Its first comment lists the variables to set. The functions
are `probe_model`, `probe_runtime`, `probe_instrument`, `probe_adapter`,
`probe_object` and `probe_steps`. Each one stops at its first failed step, also in a
condition. The [failure test](model_probe_test.sh) breaks every step in turn
and replaces each program by one that prints nothing and ends with status 0.

The [segment functions](segment_host.sh) compute the inputs, the schedule and
the predicted states of every run. [The run functions](retail_host.sh) execute
the model and compare its files. The runner independently replays all four recordings against the original
schedule and packets. The [Makoto comparison](regenerated_branches/src/comparison.mkt)
checks the canonical reports and build inputs, reads the branch files
again as data and compares the reconstructed streams directly with the
actual uninterrupted process samples. It checks the taken and two validity bits between
profiles at every cut, including all independent openings. The comparison
retains digests for the raw concatenated segmented stream, the uninterrupted
stream, and the exact reports, which in turn contain individual segment
and control hashes. Build consistency checks cover the selected model,
matching runtime inputs, shared observer files and reuse of the same model
object within each profile.

These are tests of the native model and proofs of the projected semantics.
They rely on the source readers, compiler, runtime, adapter and observation
extraction. Reinitializing a process does not demonstrate continuity of
unobserved C state. The adapter reads live GMP storage directly. The tests
do not qualify allocator or pointer safety, unobserved translation
announcements, exceptions on other paths or arbitrary Sail-to-C compilation.
