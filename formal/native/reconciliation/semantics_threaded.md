# Refinement with one persistent heap

The [reached-call proof](SemanticsReached.lean) left two premises that no
implementation can satisfy. This extension proves that fact and replaces
them. The result is still conditional. Its premises now have instances and
name the work left for each instruction.

## The earlier premises are unsatisfiable

`SemanticsABI.Storage` asks a fixed list of byte spans to hold every
mathematical input. An input contains an unbounded transaction depth.
[storage_empty](SemanticsFinite.lean) shows that no layout satisfies this
premise once a state exists. `SemanticsABI.laws` and `SemanticsABI.steps`
take it as a hypothesis, so they say nothing about a real image.

`SemanticsReached.Obligations` asks for the same exact readback, but only at
reached inputs. `reached_bounded` limits the number of such inputs by the
size of the register footprint. `obligations_empty` refutes the obligations
for every model that reaches an injective sequence of inputs. It does not
prove that the real decoder reaches such a sequence.

The theorems in those modules remain valid as conditional statements. They
must not be cited as evidence about the compiled model.

## The replacement

[SemanticsThreaded](SemanticsThreaded.lean) describes the C side as a
sequence of relations on one evolving heap. The phases are the early checks,
the instruction body, destructors, the exception flag and the return. Each
phase may finish, diverge or fail. `fails` covers undefined behavior and
exhausted resources.

The Sail side permits a set of answers for register reads, feature tests and
constrained choices at each call. The body relation may also permit several
results.

`Duties` lists what an implementation must establish at calls that the real
dispatch table can select. The relation between a heap and a mathematical
state is chosen by the user. It may follow pointers, so an unbounded integer
can live in GMP storage.

From `Duties`, for every wrapper depth and every pair of related states

| Theorem | Statement |
| --- | --- |
| `refinement` | Each result of a C step is a result that unrestricted Sail permits, with related final states |
| `prefixes` | The same holds for any number of steps, carrying the heap along |
| `infinite` | An infinite C execution has a permitted infinite Sail execution related at every step |
| `progress` | The C relation has a run of every length when each phase has an answer |

A C step that diverges can only match a Sail body marked `silent`. A C step
that fails matches nothing, so `Duties` rules it out.

Undecoded instructions, UNDEFINED and UNPREDICTABLE results use the ordered
dispatch table of the earlier proof. An unchecked decoder exit must be
reached with a clear flag. `unchecked` derives this from a returning path in
the checked call graph.

[SemanticsBehaviors](SemanticsBehaviors.lean) contains the relational
evaluation of wrapper programs that these proofs use.

## Why the premises are not vacuous

[SemanticsInstances](SemanticsInstances.lean) turns any earlier
deterministic model into an instance. `agreement` shows that its Sail side
equals the earlier definition. `mirror_duties` proves every duty when no
body raises, and `instance_runs` shows that runs of every length exist, over
any state space. This instance is an abstract mirror of the model. It is not
the compiled C.

[SemanticsBodyDuty](SemanticsBodyDuty.lean) proves the body duty for five
real targets from their LLVM text. [SemanticsDecoder](SemanticsDecoder.lean)
proves the early checks, body and return of three complete decoders. See
[the body proofs](semantics_bodies.md).

## What remains open

* The body duty for 2,568 of 2,573 targets
* The early phase for 3,906 of 3,909 decoders. Register reads, feature tests
  and choices must be connected to the LLVM code.
* The settle, close and leaf duties, and all external wrapper primitives, for
  the LLVM code. The three proved decoders have no destructor.
* Allocation failure in the runtime and in GMP
* Barrier events. The generated C drops them.
* The LLVM projection, optimizer and ARM64 backend

No instruction is connected from fetched word to final state yet, because
the dispatch code that calls each decoder is still open.

## Reproduction

```sh
e=target/services-02
d=formal/native/reconciliation
python3.12 -OBS "$d/semantics_threaded.py" \
  --semantics "$e/qualification-semantics-20261222" \
  --integrated "$e/qualification-integrated-20261222" \
  --packet "$e/qualification-sail-20261221" \
  --arm "$e/qualification-dispatch-20261221/arm64" \
  --bodies /path/to/body/report --lean-bin "$(lean --print-prefix)/bin" \
  --jobs 3 --out /path/to/new/folder
```

This rebuilds and kernel-checks the 293 earlier modules first. Pass
`--closure DIR` with their compiled objects to repeat only the new modules.
Such a run writes no report. `--archive FOLDER --bodies FOLDER` checks a
recorded run without Lean. Twenty-one changed definitions or statements and
four changed compiled functions must fail at the named theorem.

The [Makoto reader](semantics_records/README.md) checks the active driver
hashes before accepting either the issued or current identities in a
stored report. Fresh reports use the current identities.
