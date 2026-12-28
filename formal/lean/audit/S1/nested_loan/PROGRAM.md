# Discharging AllGoals for two nested-loan programs

This [companion audit](../nested_loans.py) extends the
[nested-path audit](../NESTED-LOANS.md) to all three user-defined bodies
of two checked Core programs. It derives `S1.AllGoals` and uses
[`S1.sound`](../Soundness.lean) to prove safety, termination and the
specified returns. The original standalone audit remains independently
reproducible.

## Reproduction

Use a frozen source tree, Python 3.12, the locked offline Rust
dependencies, Lean 4.30.0 and its matching `leanchecker`. From the root
of that tree on Apple ARM64 run

```sh
set -eu
export RUSTUP_TOOLCHAIN=1.94.1
export CARGO_BUILD_JOBS=2
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --locked --offline --release -p kamotsu -p makotoc
export PATH="$CARGO_TARGET_DIR/release:$PATH"
export ELAN_TOOLCHAIN="$(cat formal/lean/lean-toolchain)"
tool="$CARGO_TARGET_DIR/release/kamotsu"
shasum -a 256 "$tool"
python3.12 -B formal/lean/audit/S1/nested_loans.py --program --release --jobs 2 --kamotsu "$tool"
```

The pinned run used compiler SHA-256
`397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3`.
The driver uses a private read-only copy and checks its hash after the
audit. Supply `--kamotsu` to include native coverage, verification,
locked rebuild and refusal checks. The Lean results apply independently
of the prover selected by a package.

## What connects the goals and the bodies

The audit reuses the checked statements, typed declarations and raw
Core from the [five pinned inventories](observer/pins.json).
Core identifiers use the SHA-256 domain tag `makoto.core.v1` followed by
a zero byte and the canonical bytes. Each generated `linked` theorem
starts from a projection of those bytes.
The matching `accepted` theorem witnesses that such a projection exists.
Uniqueness identifies the program used in the proof.

- [The table projection](../NestedLoanProgramTable.lean) checks the
  function table, entry, reference modes, absence of hidden effects,
  helper argument and temporary types, exact positive-length clauses
  and the empty main. It uses the [existing routine reader](../LoanCore.lean)
  for the local commands, call and both unit returns. Lean also checks
  the projected body and [record and local tables](../NestedLoanFixture.lean)
  against the expected declarations for each case.
- [The statement bridge](../NestedLoanProgramClaims.lean) constructs
  mathematical records for both rows from arbitrary bytes. It proves
  the array and scalar premises and instantiates every original
  declaration of Baseline and Copy. It supplies the actual temporary
  values in binding order, proves both helper preconditions and carries
  the bounds and separation facts in the caller result. The two helper
  index declarations apply to independently sized byte slices.
- [The local execution proof](../NestedLoanProgramLocals.lean) uses
  `execute` with the original site numbers. A local fault stays a fault
  in the S1 operation. The two bounds proofs allow the helper to read
  and replace byte zero without restricting the other elements.
- [The program proof](../NestedLoanProgram.lean) checks the snapshot,
  helper precondition, decrease from function 6 to 5, every helper
  return allowed by its proved postcondition and the real
  `Loans.Site.resume` operation. Concrete setup and separation checks
  also reduce directly in Lean for the fixed endpoints. The caller
  result includes the type and readback guarantees, equality of all
  write-back orders and preservation of protected slots.
- [The inverse rule](../NestedLoanProgramRefusal.lean) extracts
  necessary conditions from any purported `AllGoals` proof, then
  contradicts a specific condition for each of the three changed bodies.

## Domain and observations

| Function | Legal starts | Return guarantee |
| --- | --- | --- |
| `put` | Two independently chosen byte lists of any lengths fitting 64-bit `usize`, plus arbitrary bytes `b` and `c`. Copy requires both lists nonempty. | Sets `b` to 8 and `c` to 9, keeps the shared list and, in Copy, replaces only the first byte of the mutable list with the first shared byte. |
| `fan` | All possible fourteen-byte pairs, with the five temporary slots initially empty. | Writes 8 to left byte 2 and 9 to the right flag. Copy also copies right byte 0 to left byte 0. All other bytes keep their original values. |
| `main` | Empty frame. | Returns unit with the frame unchanged. |

The projection covers the five bodyless intrinsics by excluding their
entry points. None can be called by these three bodies. The
`Bridge.full` theorem proves a complete, safe execution for every
caller input. Every finite run satisfies its safety condition and either
takes the S1 cut alternative or returns the exact result for that same
input. `Bridge.inputUnique` prevents switching the input in an
existential postcondition. For the helper and main, `S1.Correct` gives
the corresponding all-input guarantees.

| Variant | S1 conclusion | Native replay |
| --- | --- | ---: |
| Baseline | `AllGoals` and `Correct` | 6/6 |
| Copy | `AllGoals` and `Correct` | 10/10 |
| Overlap | `¬ AllGoals` because the snapshot aliases two exclusive arguments | 5/6 |
| PastEnd | `¬ AllGoals` because the caller bounds check fails | 5/6 |
| Empty | `¬ AllGoals` because the successful snapshot supplies an empty first slice | 9/10 |

The extra replay checks the original 134 conclusions plus 23 bridge
theorems and five links to the decoded tables. All 162 undergo the
transitive assumption check allowing only `propext`, `Classical.choice`
and `Quot.sound`. Each module also passes through `leanchecker`.
Baseline and Copy both pass the native release gate. The
[two nested preconditions](../NESTED-LOANS.md#native-field-slices)
have separate [receipt proofs](../../NativeProof/FIELD-SLICES.md).

The proof is specific to the pinned programs. It relies on the checked
observer, frontend and statement inventory for the link from source to
the observed Core and propositions. It provides no general translation
theorem for arbitrary Ukehi inventories, receipt formats, arbitrary
intrinsic effects, machine code, or the production runtime.
