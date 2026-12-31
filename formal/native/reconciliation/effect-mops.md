# Positive MOPS size choices

The four CPY, CPYF, SET and SETG bodies cover 40 decoder calls with
200 argument positions. Their eight outer loops use two size stubs.
Sail leaves both replies unknown in `src/stubs.sail` at lines 108 and
373. The sealed generated C chooses zero in both places. On a nonempty
stage this can fail *before the next iteration*.

* CPY and CPYF require `0 ≤ 8B − 1 < 8N` before reading. The pinned C
  specializes the copy buffer to one byte. With N = 1 the only integral
  solution is B = 1. Zero fails the lower bound in both directions.
* SET and SETG admit zero through the replication width assertion.
  Zero also passes SETG's four low-bit check. With a non-pair store,
  `Mem_set__2` uses the full size as alignment. `IsAligned__1` calls
  `Align_bits`, whose integer quotient has that alignment as divisor.
  Both divisor sign checks in generated `zfdiv_int` fail at zero, so the
  path goes to `tdiv_int` and the runtime's `mpz_tdiv_q`. The trials stop
  at the invalid store request. They never perform this division.

## Candidate and premises

The packet includes `choices.patch` against the fixed `armv9.c`. It keeps
the original qualification intact. The two edits return 1 for copies and
the incoming alignment for stores. At these sites the latter is 1 for
SET and 16 for SETG. A disposable copy with the patch applied has SHA-256
`a743e9631c37fe596d7ae91a8286aed38433edb5f9603cbe152d11b3e481da09`.

[Six arithmetic lemmas](EffectMopsChoice.lean) check the slice, size bounds,
alignment and one-tag count. The remaining stage magnitude must be positive
on entry to the step. For signed copies the sign of the size must agree
with the stage. SETG also requires the remaining magnitude and effective
address to be multiples of 16. The proof covers adding aligned offsets
modulo 2⁶⁴. Six false arithmetic claims must fail.

The reader binds the local checks to the pinned normalized loop operands,
including both nested tag loops. The test harness extracts all eight generated
outer loops and compiles the candidate helper bodies under distinct names.
It links the baseline helpers and alignment predicate from the sealed object.
It supplies Main-stage locals, separate buffers, deterministic byte reads,
an assertion observer and recording replacements for memory, tag and X
writes. A separate oracle checks all 43,758 ordered records.

Each policy has 450 trials across ten paths, fifteen stage lengths from
0 to 64 blocks, and three residual lengths. Per policy 30 trials enter
with zero stage size. Baseline observations include 252 invalid slices
and 168 zero-width stores. Candidate observations include 9,030 data writes
and 1,806 tags. This experiment assumes successful primitive responses,
admissible stage inputs and an eight-bit copy buffer. It leaves stage setup,
faulting accesses, full model integration, and semantic refinement of the
unknown Sail choices open.

## Replay

Run `sh formal/native/reconciliation/choice_trials/test.sh` from the
repository root for the [portable Makoto checks](choice_trials/README.md).
The fixtures include independent C observations from a reconstructed
model. Fresh production replay still requires the sealed model and
object. Both readers rejected the reconstructed packet under those pins.

Use the same inputs as the execution value packet. To generate fresh
evidence on the qualified Apple Silicon toolchain, run from this directory

```sh
python3.12 -OBS integrated_build.py --run-mops --packet "$packet" --arm "$arm" \
  --inner "$inner" --values "$work/values" --object "$obj" \
  --gmp /opt/homebrew/opt/gmp --lean-bin "$leanbin" --out "$work/mops"
```

For offline replay replace the arguments starting at `--object` with
`--archive "$work/mops"`. This mode regenerates the driver, oracle,
patch and binding tables and checks the archived bytes and proof logs.
