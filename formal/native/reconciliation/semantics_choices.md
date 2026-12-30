# Two permitted outcomes for a single reset input

In the supplied Sail model, `ConstrainUnpredictable` returns an unspecified `Constraint`. The 37 guarded calls for `Unpredictable_LDPOVERLAP` all admit `UNKNOWN`, `UNDEF` and `NOP`. On an exclusive pair load with equal destination fields, `UNDEF` raises `Error_Undefined`. `NOP` calls `EndOfInstruction`, which raises `Error_ExceptionTaken`. These paths leave the decoder before the load.

The [Lean proof](SemanticsChoices.lean) changes just this key in the provisional policy. Both resolutions satisfy all 277 checked assertions and leave the unguarded fallback keys unchanged. `all_registers` derives distinct early exits for all 4,096 combinations of destination, base, width and acquire bit in the selected LDXP and LDAXP paths. `no_single_result` additionally evaluates the raw Sail and C dispatch tables for four concrete words from SEE −1. It uses the actual normalized path programs and proves the provisional C exit is permitted. No single fault can be equivalent to the full set of permitted source faults. The proof quantifies over arbitrary prior decoder stores and remaining observations, with no premise about executing the memory operation.

## Reset experiment

The [Makoto reader](overlap_choices/src/main.mkt) and [process host](integrated_proof.py) use the complete provisional object and a second compilation differing only in the single `LDPOVERLAP` switch value. Each process runs `model_init` and `__InitSystem`, installs one little-endian instruction at reset PC zero and invokes `step_model` once. The driver checks every general register, PC, instruction, SEE, EL, SP selector, nRW, ESR_EL3, ELR_EL3, SPSR_EL3 and FAR_EL3 before and after each step. It requires the wrapper to return with no pending exception.

| Word | Instruction fields | SEE | Provisional PC | Alternate PC |
| --- | --- | ---: | ---: | ---: |
| `887f0441` | LDXP W1, W1, [X2] | 580 | 512 | 4 |
| `887f8441` | LDAXP W1, W1, [X2] | 579 | 512 | 4 |
| `c87f0441` | LDXP X1, X1, [X2] | 580 | 512 | 4 |
| `c87f8441` | LDAXP X1, X1, [X2] | 579 | 512 | 4 |
| `c87f0c41` | LDXP X1, X3, [X2] | 580 | 4 | 4 |

For the four overlaps the provisional object records ESR_EL3 `0x02000000` and SPSR_EL3 `0x3cd`. Both registers remain zero under `NOP`. In the distinct-destination control both objects load `0xc87f0c41` into X1 from address zero.

The native observations establish reachable differing post-states on these two builds. The Lean result concerns the normalized decoder exit, conditional on the existing readers and their interpretation of the unspecified choice. The archive does not demonstrate execution of a separate Sail interpreter or prove a full source-to-object semantics. The distinction matters when stating the assurance goal. Fixing the same policy on the two sides allows a deterministic correspondence claim. For a source admitting every listed choice, the applicable direction is that each emitted behavior is permitted by the source. Equality with the entire source behavior set already fails at this observable decoder exit.

## Replay

Use Kamotsu built from this checkout. The [observer fixture](mops_observer/README.md)
checks the driver without an archive. From the repository root, check
the single switch edit, all 37 uses, both path locations, ten reset
observations and twelve refusals with

```sh
sh formal/native/reconciliation/overlap_choices/test.sh
sh formal/native/reconciliation/memory_receipt/test.sh
```

With the qualified inputs present, run

```sh
e=target/services-02
d=formal/native/reconciliation
python3.12 -OBS "$d/integrated_proof.py" --run-memory \
  --packet "$e/qualification-sail-20261221" \
  --arm "$e/qualification-dispatch-20261221/arm64" \
  --choices "$e/qualification-integrated-20261222" \
  --archive "$e/qualification-semantics-20261222/choices"
```

The portable command uses the Makoto readers to check the pinned proofs,
dispatch inputs, alternate source, expected observations and sealed
receipt without running Lean or the Arm models. A fresh run on the
qualified Darwin ARM64 toolchain needs Lean 4.30.0, `leanchecker`, the
provisional build and GMP.

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/integrated_proof.py" --run-memory \
  --packet "$e/qualification-sail-20261221" \
  --arm "$e/qualification-dispatch-20261221/arm64" \
  --choices "$e/qualification-integrated-20261222" \
  --policy-build "$e/armv9-policy-20261222" \
  --lean-bin "$(lean --print-prefix)/bin" --gmp /opt/homebrew/opt/gmp \
  --jobs 3 --out "$work/choices"
```

The fresh run checks 80 modules, nine false claims and ten one-step programs. The false claims cover swapped policy outputs, rejected or removed permission to answer NOP, a changed destination field, an acquire-bit change, merged fault constructors and a changed source location.

## Port comparison

The two readers agreed on 14 accepted cases and 47 refusals. A
controlled host run matched all five files byte for byte, including
the 200-byte patch and the proof report, and rejected all six archive
mutations. Lean and `leanchecker` covered 80 modules, reusing 68
identical dispatch modules from the decoder replay. The log audit
validated 214 declarations including 13 in `SemanticsChoices`.
Lean rejected all nine false claims and the seven constraint controls.

The available C listing came from an earlier station. Its raw dispatch
retained a match-failure call rejected by today's reader. The comparison
used controlled dispatch records, the 3,909-name join fixture and the
two selected path locations. Matching source lines supplied adjusted
guard locations. The local C build used the nine policy rules, the
current temporary name and four missing option declarations. The two
hosts independently linked both objects against the pinned runtime,
produced identical executable digests for each object and passed all
ten reset trials. These checks leave reproduction with the issued
provisional and alternate objects to the qualified commands above.
