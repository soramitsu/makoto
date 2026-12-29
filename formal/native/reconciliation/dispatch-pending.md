# Reaching the unmatched instruction catch from reset

The stock compiler's unmatched catch is reachable in the complete Arm
9.4 model. One example uses the first eleven A64 instructions of
[the reset harness](thumb_machine.c) with SPSR_EL3 set to `0x1d0`.
The exception return targets A32 at `0x1000`. Store the little-endian
word `0x0160006e` there. The dispatcher writes `SEE = 3772` and raises
`Error_ConstrainedUnpredictable`. The instruction wrapper has no
matching catch. This path differs from the scripted physical SError in
[the wrapper check](top-control.md).

## Observations and interpretation

[The checker](pending_faults/README.md) selects every constrained result
with incoming `SEE = -1` from the [dispatch probes](dispatch.md).
The sample contains 17 A32 words and six T32 words. For T32, RAM
contains the high halfword first. There are no stand-in handlers or
forced exception flags in the reset program. All 12 recorded states
before the final instruction, including the reset state, agree with
the corresponding A32 or Thumb boot in the earlier collection.
The Makoto checker compares all 55 fields
in each state, checks the stop and repaired exit, and renders the
ordered Lean cases.

The stock C reaches `try_154099` in `z__InstructionExecute`. After
restoring `have_exception` it falls through to a copy of `zgsz3250207`
without an assignment on this path. A private copy contains one
instrumentation site between flag restoration and the common label.
It requires the constrained exception, records the PC, encoding, word
and signed `SEE` and stops with exit status 86. All 23 cases reached
that stop. The observation gives no semantics to a later read of an
uninitialized C object. In particular it cannot establish which effects
would be visible after a post-execution hook in an optimized binary.

The new compiler emission ran all 23 images without the stop. Each
returned to the harness with the flag set, the constrained exception,
the same encoding and word, the measured `SEE` and PC `0x1000`.
The location is checked in the proof model and the dispatch probes. These runs
used the object with SHA-256
`4d9c8abf10047b6a29c4700923148894e3dee86cac7553cfd4782e8a5d600e23`.
The [combined replay](dispatch_links/src/closure.mkt) recompiled 87 modules and
ran `leanchecker` on each. The 42 additional dependency checks include
24 for the pending path and 18 for wrapper and dispatch composition.

[The Lean cases](DispatchPending.lean) use an abstract successful
fetch at the observed address. They check dispatch on the assembled
word, the signed update, exception location and the full wrapper path
through the step. A call to an instruction body would produce a
different boundary. Each Sail path propagates the exception with
PC `4096`. The stock C interpretation ends at the pending boundary.
The repaired program uses the same verified decoder and propagates
the same fault. These are proofs about extracted programs. They rely
on the readers, on the meanings of the external calls on this path,
and on the observations for the eleven-instruction setup.

## Reproduction

Use Kamotsu from this checkout and follow [the compiler guide](runtime-reads.md)
through compilation of the fixed model. Use an absolute `packet` path to the unpacked dispatch
qualification. The first command builds the instrumented original,
then links a separate driver to the same repaired Arm object used in
the continuous execution. Use fresh paths for `pending-work`,
`pending` and `linked`.

~~~sh
d="$PWD/formal/native/reconciliation"
c="$packet/arm64/compiler"
python3.12 -OBS "$d/dispatch_audit.py" --reset-faults --packet "$prior" \
  --reference "$packet/arm64/thumb/collection" \
  --model "$work/fixed/arm-v9.4-a/c/armv9.c" \
  --build "$work/variant-fixed/build.json" \
  --object "$work/variant-fixed/native/armv9.o" --gmp "$gmp" \
  --clang /usr/bin/clang --work "$work/pending-work" --out "$work/pending"
cmp "$work/pending/traces.json" "$c/pending/traces.json"
cmp "$work/pending/exits.json" "$c/pending/exits.json"
~~~

To recheck the recorded report and run the combined kernel proof,
set `lean_bin` to the Lean 4.30.0 bin directory. The first command
only reads data. The second compiles the combined set from source and
runs leanchecker on every module. Its `--archive "$c/linked"` mode in
place of `--lean-bin` and `--out` compares recorded inputs offline.

~~~sh
python3.12 -OBS "$d/dispatch_audit.py" --reset-faults --packet "$prior" \
  --reference "$packet/arm64/thumb/collection" \
  --model "$c/fixed/arm-v9.4-a/c/armv9.c" --build "$c/fixed/build.json" \
  --archive "$c/pending"
if [ "$(uname)" = Darwin ]; then ulimit -S -s 65520; fi
python3.12 -OBS "$d/dispatch_audit.py" --linked --dispatch "$packet/arm64/dispatch" \
  --wrappers "$c/variant" --selection "$c/fixed/dispatch.json" \
  --pending "$c/pending" --lean-bin "$lean_bin" --out "$work/linked"
cmp "$work/linked/report.json" "$c/linked/report.json"
~~~

The portable test uses a synthetic C fragment and reset histories.
The second command checks the 13 changed histories and exits against
the retained collection without building a model.

~~~sh
sh "$d/pending_faults/test.sh"
python3.12 -OBS "$d/dispatch_audit.py" --reset-faults --controls --packet "$prior" \
  --reference "$packet/arm64/thumb/collection" --archive "$c/pending"
~~~
