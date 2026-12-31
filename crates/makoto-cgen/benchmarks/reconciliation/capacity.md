# One capacity check per receipt batch

A receipt can increase a receipt counter by one. Each amount contributes
a single unsigned 64-bit value, so adding it to a two-word total can carry
at most once. For a batch of length `n`, compare **both counters and the
five high words** with `u64::MAX - n`. When all seven comparisons pass,
every sum fits for the entire batch. The low words may still carry.

This opt-in Makoto 0.2 implementation uses the same public contracts and
error priority as the [payment version](payment.md). The
[private functions](room.mkt) and [predicate](room.spec.mkt) apply after
all eight lengths agree and the length is at most 65,535. A shape error
returns code 7 without recording anything. When capacity is uncertain, the
original per-row checks still run. The guard alone never refuses a row.

For example, with three rows remaining, a high word of `u64::MAX - 3`
can accept three carries. A starting high word of `u64::MAX - 2` selects
the checked path. The three rows might still fit, or an earlier row
might fail validation. In either case the caller sees the first failing
index and code, with every total for exactly the accepted prefix.

## What is checked

The [generator](room.py) derives both loops from the checked payment
loop. They share the accounting invariants, validation order, prefix
proof and writeback. The new loop adds `enough(acc, len - i)`. The
postcondition of `record_room` establishes this bound for one fewer row
and preserves collected plus waived minus scheduled even for an initially
unbalanced record. These facts let the native checker discharge the
loop proof within its existing search limits.

The release uses `makoto-linear/4` and the frozen `7f2d9dfc` tool pair.
It is an unreviewed S0 rehearsal. The change is confined to a disposable
library and its qualification tools. The compiler, checker and original
NiuePay checkout are unchanged.

| Native proof inventory | Proved |
| --- | ---: |
| `has_room` | 10 |
| `add_room` | 14 |
| `record_room` | 288 |
| `record_batch` | 527 |
| `record_one` | 512 |
| `add_wide` | 14 |
| Other functions and examples | 270 |
| **Total** | **1,635** |

There were zero assumptions and zero open obligations. Against the payment
release, 1,052 IDs survived with the same classes and dependencies. Every
surviving goal digest changed. The set lost 110 batch IDs and gained 583 IDs.
The verifier checked the new evidence for every ID. Rebuilding from the lock
reproduced all 1,638 files including the lock, as well as the generated C,
object and all 16 Mach-O sections. The whole-file SHA-256 changed on relink.
The 1,160 linked bytes of `record_batch` matched in both images.

The [ARM64 qualification](../../../../formal/native/reconciliation/README.md#batch-capacity)
documents which code, input and memory properties the separate Lean audit
covers. Source replay runs with Lean and elan outside the tool path.

## Reproduce

Start from the pinned NiuePay fixture and the [original](README.md),
[carry](../../../../formal/native/reconciliation/README.md#comparing-the-two-releases)
and [payment](payment.md) runs of the same tool pair.
Use new output directories. The release compiler pair is in `TOOLS` and
the maintainer Lean 4.30.0 bin directory is in `LEAN_BIN`. The first two
commands build and time a new release with the [Makoto driver](README.md#reproduce-locally).
The rest read the archived `room-run`.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
fixture=../niue-payments/niue-makoto/money/reconciliation
python3.12 -OB "$bench/room.py" --checkout "$fixture" room-package
python3.12 -OB "$bench/run.py" room-package --tools "$TOOLS" \
  --samples 120 --mutations --out new-room
bash "$audit/carry_run.sh" --variant room --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output replay.json
bash "$audit/room_archive.sh" --controls --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output projection-controls.json
bash "$audit/room_archive.sh" --inputs --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run
bash "$audit/room_verify.sh" --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run \
  --lean-bin "$LEAN_BIN" --output room-proof
sh "$audit/column_tests.sh" --imports room-proof \
  --lean-bin "$LEAN_BIN" --output memory-controls
python3.12 -OB "$bench/room_controls.py" edge --baseline room-run
```

Alternatively, `python3.12 -OB "$bench/room.py" batch-run room-package --mutants "$fixture/rejection/mutants.py"`
uses the original archive. The two routes reproduced identical inputs,
including the mutation driver. That driver can also be run separately
on a fresh copy with `python3.12 -OB room-package/rejection/mutants.py --kamotsu "$TOOLS/kamotsu"`.

## Comparing Rust

The primary test chains 16 calls for one million rows. The additional
[distribution runs](mixes.md) reset the initial totals for each slice.
The archive has three Rust controls. The first uses the original checked
`u128` loop. The second also uses payment validation. The third gives Rust
the same batch bound, checked fallback and payment shortcut. Their Makoto
counterparts are the `original`, `matched` and `headroom`
[references](driver/reference.mkt). All controls use the same eight columns.
Each archived build checked the Makoto object and linked batch bytes before
recording samples. To time the three references again, run
`sh "$bench/driver/study.sh" --references "original matched headroom" new-room/kernel.c new-trials`.
The commands below check the archived trials.

```sh
for run in first repeat; do
  python3.12 -OB "$bench/mixes.py" room-run --room --replay "orig-$run"
  python3.12 -OB "$bench/mixes.py" room-run --room --matched --replay "matched-$run"
  python3.12 -OB "$bench/mixes.py" room-run --room --headroom --replay "headroom-$run"
done
python3.12 -OB "$bench/mixes_controls.py" room-run orig-first --room
python3.12 -OB "$bench/mixes_controls.py" room-run matched-first --room --matched
python3.12 -OB "$bench/mixes_controls.py" room-run headroom-first --room --headroom
python3.12 -OB "$bench/compare.py" room-run --room --first orig-first --repeat orig-repeat \
  --matched matched-first --matched-repeat matched-repeat --headroom headroom-first \
  --headroom-repeat headroom-repeat --output comparison.json --require-faster
```

The last command exits 2 if any elapsed comparison misses the gate.
It rejects missing runs, duplicate trials and substitutions of a different
Rust reference. A profile must win a strict majority of pairs and have
a median paired Makoto/Rust time below one in both runs. Thread CPU time
helps interpret scheduling noise and does not change this rule.

## Results on 14 December 2026

On an Apple M1 Ultra, the chained million-row test passed **17,867,493
checks** with zero mismatches. Relative to the original optimized Rust
columns it ran **1.2875×** as fast by median paired elapsed time (71 wins
in 120 trials) and **1.3096×** by thread CPU time (113 wins). Against
the Rust receipt layout the corresponding figures were 1.3984× (74)
and 1.4172× (114). These are medians of paired speedups. Ratios of the
unpaired medians give a misleading estimate on this host.

### The same million-row chain with both optimizations in Rust

The [chained comparison](room_chain.py) keeps the primary driver, flags,
Makoto object and linked batch bytes. It also checks the adapter guard,
timed closure and 16 call ranges against the primary program. Only the
Rust column validator and loop change. Each call starts with the
preceding call's results. Both runs passed 17,867,493 checks and agreed
on all seven final totals.

| Clock | First paired speedup | Repeat | Makoto wins | Six-order cycles won |
| --- | ---: | ---: | ---: | ---: |
| Elapsed | 1.020689× | 1.018579× | 94/120, 93/120 | 18/20, 17/20 |
| Thread CPU | 1.021130× | 1.019151× | 97/120, 96/120 | 19/20, 19/20 |

These are Rust times divided by Makoto times. With the same shortcuts,
the observed lead on this ledger was about **2%**. One-minute host load
fell from 451 to 413 to 386. The two measurements use one newly linked
executable. Each cycle covers all permutations of the three implementations.
The offline reader checks all 240 trials and rejects duplicate data.

```sh
python3.12 -OB "$bench/room_chain.py" room-run --replay chain --require-faster
bash "$audit/room_archive.sh" --archive room-run --chain chain
```

### Workloads with each slice reset

The table below gives **Makoto time divided by Rust time** for the
distribution tests. Lower is better. Each cell gives the first run and
repeat, with Makoto wins out of 120 in parentheses. The first three
comparisons use elapsed time. The last column gives CPU time for the
reference with both optimizations.

| Workload | Original Rust | Payment shortcut | Both shortcuts | Both, thread CPU |
| --- | ---: | ---: | ---: | ---: |
| Retail | 0.7692 (113) / 0.7603 (101) | 0.8156 (96) / 0.8091 (71) | 0.9803 (92) / 0.9779 (99) | 0.9804 (99) / 0.9799 (98) |
| Balanced | 0.7915 (117) / 0.7915 (108) | 0.8638 (103) / 0.8543 (68) | 0.9807 (90) / 0.9865 (71) | 0.9807 (96) / 0.9857 (87) |
| 95% payment | 0.7479 (120) / 0.7514 (108) | 0.7860 (113) / 0.6872 (70) | 0.9864 (69) / 0.9895 (76) | 0.9923 (70) / 0.9917 (74) |
| 95% maintenance | 0.7070 (111) / 0.7073 (109) | 0.7834 (106) / 0.7751 (84) | 0.9905 (66) / 1.0051 (50) | 0.9983 (61) / 1.0061 (48) |
| Carry | 0.7906 (120) / 0.7904 (106) | 0.8634 (104) / 0.8633 (89) | 0.9835 (74) / 0.9844 (86) | 0.9830 (83) / 0.9836 (94) |
| Late mismatch | 0.7660 (119) / 0.7637 (102) | 0.8172 (98) / 0.8139 (102) | 0.9808 (78) / 0.9782 (80) | 0.9785 (84) / 0.9777 (88) |
| Late overflow | 0.9508 (115) / 0.9513 (99) | 1.0161 (24) / 1.0121 (42) | 1.0139 (38) / 1.0175 (28) | 1.0146 (34) / 1.0190 (21) |

Makoto passed **7/7**, **6/7** and **5/7** elapsed gates respectively.
The late overflow case starts near capacity, forcing the checked path.
Rust with the same payment rules won in both trials of that case.
Maintenance was close and changed winner on repeat with both shortcuts.
The joint gate therefore exited 2. Apple Clang 21.0.0 and rustc 1.97.1
used the [recorded release flags](run.py). All 5,040 pairs are retained.
One-minute load readings ranged from 11 to 609. The two runs with both
shortcuts recorded loads of 247–288 and 354–609. Small margins need a
repeat on a quiet host before making a deployment decision.

## Controls and portability

The boundary driver compared 4,674 batches covering
3,742,517 accepted rows. It exercised both sides of every capacity threshold
and codes 0 through 6. The main run separately checks shape failures.
Each Rust control agreed with independent Python totals on 112 states.
Both specialized Rust controls also matched 9,437,184 original validation
decisions and passed all 17,867,493 regression checks. A deliberately
altered reference failed the preflight in each case. The driver's
`capacity`, `selector` and `decisions` modes repeat these comparisons
against each reference.

The [projection controls](../../../../formal/native/reconciliation/archive_mutations/src/main.mkt)
rejected 21 changes to the guard, carry, remaining count, contract,
receipts, generated code and reference implementations. These checks
complement the native verifier and the independent machine audit.
All 38 changed Makoto programs were rejected. A further [seven archive
changes](../../../../formal/native/reconciliation/archive_mutations/src/bindings.mkt) were
detected even with updated manifest hashes. These include changed
evidence bytes and incorrectly assigned evidence.

Use [the Linux procedure](linux.md) with `room-run` as the input for
each target. On Linux AArch64 and x86-64 all seven exported functions
matched the corresponding C object in both test binaries. The batch
bodies were 1,228 and 1,687 bytes respectively. Both guests passed
17,867,493 checks with zero mismatches and produced the same million-row
totals. The altered controls detected all 8,208 seeded discrepancies.
The 35 result lines agreed exactly. These tests provide execution
evidence only. Neither guest contributes timing data.

For the retained archive the following offline command
checks the input pins, object and linked functions in both guests, the
build commands, and all result lines without launching the guest programs.

```sh
python3.12 -OB "$bench/room_linux.py" --archive target/services-02/7f2d9dfc-room
```
