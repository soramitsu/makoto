# Makoto 0.1 Lean proof library

Run `./check.sh` from `formal/lean/` with the installed Lean 4.30.0 toolchain, Python 3 and a current build of Kamotsu on `PATH` or selected by `KAMOTSU`. The Lake manifest has no package dependencies. The check builds with `lake build --wfail`, compiles the fixtures offline, audits the proofs and runs the real-goal harness on Ukehi's golden modules. The token scan covers authored sources and embedded Lean, with narrow exceptions for literal Rust linker flags and named Rust source probes in the host-side audit scripts.

## Rules 2 helper checks

Chapter 04 §§9.8 and 9.12 use nine uninterpreted observations in `Makoto.V2`.
One is a lookup in a captured environment. Eight describe successful
cryptographic writes as functions of their byte and integer inputs.
The token check requires their exact names and types, in order, with no
body. It rejects an extra declaration, a changed type or an implementation
on a following line. [HostObservations](audit/HostObservations.lean) checks
that Lean elaborated all nine as sealed, total constants with no assumptions.
Equal inputs give equal observations. These observations reduce to no specific value by reflexivity.

The standalone [Makoto.V2](Makoto/V2.lean) module defines the vector carrier,
list operations, and mathematical sets and maps from A1 §11. The rules 1
prelude and its import closure stay unchanged. The native verifier does
not invoke this module. These checks do not establish support for a new
Saniwa profile or for translating map and set expressions in Ukehi.

Run `lake build --wfail Makoto.V2 Makoto.Proof.Seq` from this directory.
[ServicePrelude](audit/NativeProof/ServicePrelude.lean) compares the
slice and splice helpers with the write-back model, proves that every
duplicate-free listing gives the same cardinality, and checks insertion,
removal and replacement. To replay just these proofs, run

```sh
mkdir -p .lake/build/lib/lean/audit/NativeProof
for name in GuardedSplice ContiguousSplice ServicePrelude ServiceVector
do
    lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/audit/NativeProof/$name.olean" "audit/NativeProof/$name.lean"
    lake env leanchecker "audit.NativeProof.$name"
done
```

The independent [well-formedness audit](audit/NativeProof/WellFormedDomain.lean)
compares the predicates lifted from Ukehi with membership in the value
domain. It covers all eleven machine integer types, both slice limits,
vector capacities and elements, erased wrappers, and active enum payload
fields. It assumes the resolved projections, discriminant tests and the
result of `wide_slices(p)`. Recursive expansion failures and map or set
rejections produce no domain to check.

Run `bash audit/NativeProof/check.sh` with Python 3.10 or newer on the
path to build the independent audit modules and run the negative controls.
After that build, `bash audit/NativeProof/lowering.sh well_formed_types --mutations`
repeats just the source lift and its mutation tests.

## Replay base and termination

The A2 replay base is the pinned kernel library and the private import closure of `MakotoPkg.Goals`. The generated goals import `MakotoPkg.Defs`. The generated definitions import exactly `Makoto.Prelude` and `Makoto.Proof.Termination`. The prelude fixes the meaning of the carriers and operations. The pinned termination module imports only the prelude. Its source contributes to the base digest, and its reachable helpers are subject to the replay screen.

Each syntactic recursive call owes an ordinary `#d.termination.<n>` goal in source preorder. Its hypotheses are the parameter domain facts and the facts in scope when the call is evaluated. Its claim uses the raw integer measures. For component `j`, form the right-associated conjunction of each preceding `new[k] = old[k]` in order, then `0 ≤ old[j]`, then `new[j] < old[j]`. Join these alternatives with right-associated disjunction in component order. A one-component claim is simply `0 ≤ old ∧ new < old`.

Lean also checks the emitted recursive definition at admission. The pinned tactic proves the raw premise under the enclosing domain and branch hypotheses, then applies `Makoto.Termination.embedLast` and `Makoto.Termination.embedLex` to derive the decrease of the natural-number ranks. The tests exercise a step from zero to minus one, an equal negative prefix, three components, conditional measures and lengths of subranges, updates, pushes and concatenations.

The runner elaborates three rejected definitions independently and requires a raw-decrease diagnostic for each. The tuple mutation takes `(-3, 1) → (-2, 0)`, increasing the first raw component even though its natural rank stays zero. The strict-let and sole-wildcard mutations both evaluate `f(n)` before reaching `f(n - 1)`. At `n = 1` their first ordinary goals demand `1 < 1`.

## Producer tactics

The producer imports `Makoto.Proof.Auto`, `MakotoPkg.Defs` and `MakotoPkg.Goals`, states `theorem MakotoEvidence.ev : MakotoPkg.Goals.G<n>` and starts the proof with `unfold MakotoPkg.Goals.G<n>`. Scripts begin on that unfolded statement. The wrapper is in A1 §8.7. Section 8.5 specifies call summaries.

| Interface | Behavior |
| --- | --- |
| `ukehi_auto` | Introduces binders, substitutes equations for versions and temporaries, normalizes `decide` and `Makoto.toBool`, splits logical structure (existential hypotheses included), activates facts for selected join edges, enumerates indices of closed list literals, rewrites sequence and word operations, chains backward through universal hypotheses, instantiates them and tries arithmetic, existential witnesses or computation. |
| `ukehi_arith` | Tries linear arithmetic, then the portfolio. |
| `ukehi_bits` | Tries sequence and word normalization with a leaf solver, then the portfolio. |
| `ukehi_compute` | Tries kernel evaluation of a decidable proposition, then the portfolio. |
| `ukehi_fold f` | Proves the guards of a closed predecessor recurrence and rewrites it to a finite fold that the kernel can evaluate. Use `ukehi_fold f from 8` to retain the call at index 8 and fold the later steps. |
| `ukehi_unfold [f, g]` | Unfolds the listed definitions where present and runs the portfolio. Generated scripts use fully qualified names. |
| `makoto_decreasing` | Fixed procedure used by the trusted frontend in recursive definitions. |

For closed bounded integer quantifiers, `ukehi_auto` can translate the interval to a finite index and evaluate it in the kernel. This also handles element guards on closed arguments to recursive models. For first-order paths the portfolio tries assumption, reflexivity, `omega` and `grind` directly on the path facts. Each preliminary trial takes at most a quarter of the remaining search budget, capped at 20,000 heartbeats. If the goal stays open, the portfolio restores the original path facts before preprocessing.

The automatic model pass unfolds nonrecursive `MakotoPkg.m_*.sf_*` definitions. For an existing recursive application, the portfolio can use the function's unfolding theorem and prove its domain from local facts. This exposes one source equation per original call. When a logical split introduces a hypothesis, the collector resolves its assigned metavariables before looking for recursive calls. The unfolding tests exercise both structurally decidable integer guards and the explicitly classical element guard of `sum(Seq<u64>)`, along with kept source lets, bound match scrutinees, dependent short-circuit tests and bounded quantifiers.

`Makoto.Proof.Seq` and `Makoto.Proof.Word` supply the integer-indexed sequence laws, bitwise identities, inclusive bounds, wraps, shifts and signed truncation laws. Their simp extensions and `Makoto.Proof.Auto` are producer-side imports. Outside the base, exported proofs may refer to safe definitions and theorems as auxiliaries.

Ukehi's real goals added these steps, each deterministic and bounded:

- **Lengths and products.** The arithmetic leaf records `0 ≤ Makoto.Seq.len s` for every ground length before `omega`, since a specification `Seq<T>` parameter has no length bound in its `wf`. If `omega` still fails, it records `0 < a * b` (or `0 ≤ a * b`) for each product of two non-numeral terms whose factors `omega` proves positive (or nonnegative), and retries.
- **Backward chaining.** A universal hypothesis whose conclusion, or a conjunct of it, unifies with the target at reducible transparency is applied when unification determines every value binder. Its proof premises go to the leaf solver. Variable equations are substituted first. This instantiates a pre-head invariant at the index opened from the claim, on both sides of a `Seq.update` case split.
- **Literal indices.** An integer variable indexing a closed list literal of `n` cells is split into `x < 0`, `x = 0` … `x = n - 1` and `len L ≤ x`. Outside the cells the lookup is the carrier default (`Seq.get_of_neg`, `Seq.get_of_len_le`). Closed instances are evaluated. This runs once before structural splitting and once after it, for payloads that match arms open. A universal hypothesis whose first binder indexes a literal gains its instances at the cells.
- **Existentials.** An existential hypothesis is opened. An existential claim tries, in order, the cells of a literal its body indexes and the ground terms of its type from the goal and hypotheses.

## Deterministic limits

The instantiation pass collects value subterms in preorder from the target, then the hypotheses in local-context order. It preserves source terms through substitutions, including operands of assertions that simplify away. It adds previously unseen normalized terms before freezing the branch pool. The collector skips types, proofs, instance arguments, metavariables and variables local only to its traversal. A branch's eigenvariables are eligible.

Universal hypotheses are visited in context order and compatible argument tuples in pool order. Each binder domain is checked after earlier substitutions. Interleaved well-formedness premises survive as implications. Instance conclusions never feed the pool. The solver can first try instances about operands already present and then retry with the full set.

| Quantity | Limit |
| --- | ---: |
| Distinct ground terms per pool | 64 |
| Compatible tuples per universal hypothesis | 1,024 |
| Instances per branch | 2,048 |
| Term traversal or binder depth | 128 |
| Worklist visits when unfolding nonrecursive models | 512 |
| Cells of a list literal whose indices are enumerated or instantiated | 64 |
| Enumerated index cases per goal, and literal instances per goal | 1,024 each |
| Length facts and product sign facts per arithmetic leaf | 64 each |
| Witness candidates per existential claim | 64 |
| Portfolio search per invocation | 100,000 Lean heartbeats, capped at three quarters of the enclosing declaration's remaining budget |

Exhaustion leaves the obligation open. The search midpoint fixtures exercise sortedness at a fresh index and at the midpoint. The instantiation regressions also cover dependent domains, interleaved guards, a disappearing assertion and an over-budget tuple product.

## Real generated goals

`tests/real/run.sh` checks the portfolio on the modules Ukehi actually emits. It reads `crates/ukehi/tests/golden/<program>/{Defs,Goals}.lean` and `goals.txt` without changing them. It copies each pair to `.lake/real/<program>/MakotoPkg/` and compiles it under the three fixed frontend options. It then elaborates the exact A1 §8.7 wrapper with `ukehi_auto` for every goal and audits each closed proof as above. `check.sh` runs it and prints a skip message when the golden directory is absent.

```
lake env bash tests/real/run.sh                      # all programs, audited
lake env bash tests/real/run.sh --program touch_slice --goal 12 --no-audit
lake env bash tests/real/run.sh --golden DIR --record observed.txt
```

`tests/real/expected.txt` lists one line per goal: `<program> G<n> auto|script|open <obligation id> [note]`.

- `auto`: `ukehi_auto` must close the goal.
- `script`: `ukehi_auto` must leave the goal open, and a stored script must close it.
- `open`: `ukehi_auto` must leave the goal open, and `tests/real/refute/<program>.lean` must prove `¬ MakotoPkg.Goals.G<n>`. No script may exist for such a goal.

A `<program> Defs rejected` line requires Lean to refuse the definitions with the `makoto_decreasing` diagnostic. The harness then elaborates the goals against the empty `Defs` module of A1 §1, which is possible because they do not mention the definitions. The run fails on any difference, including a `script` goal that `ukehi_auto` now closes. In that case, update the file.

Scripts use the package format of A2 §7: `tests/real/proofs/<program>/<module>/<item>.proof`, with entries headed `-- @goal <obligation id> <goal digest>`. A recorded digest that differs from `goals.txt` fails as stale. No golden goal needs a script today. The four model scripts shown below also close goals that `ukehi_auto` closes. They show the manual route for variants beyond the published bounds.

| Model script | Technique |
| --- | --- |
| `binary_search/main/main.proof` (`main::main#s2.precondition.1`) | Unfold `sf_sorted`, bound both indices with `omega`, `rcases` into 36 cases and `decide`. |
| `touch_slice/main/touch.proof` (`main::touch#s1.invariant_preserved.2`) | Rewrite with `Seq.get_update`, split, and instantiate the pre-head invariant on both sides. |
| `factorial/main/fact.proof` (`main::fact#s7.postcondition.1`) | Recover `n ≠ 0` from the Boolean temporary, then use `Int.mul_pos`. |
| `ledger_sum/ledger/sum.proof` (`ledger::sum#d.spec_wf.1`, `.2`) | Add `Seq.len_nonneg`, then use `omega`. |

Coverage on the 160 golden goals: **140 close with `ukehi_auto`**, none needs a script and **20 stay open with checked refutations**. Before this pass, `ukehi_auto` closed 131. The newly closed goals are binary_search G26–G29 and G31, ledger_sum G1–G2, touch_slice G12 and factorial G6.

| Program | Goals | Closed by `ukehi_auto` | Open, refuted |
| --- | ---: | --- | --- |
| aggregates | 18 | G2–G6, G8–G18 | G1, G7: `x + 1` and `x + 9` on an i32 field with no contract |
| assert_pair | 2 | G1–G2 | — |
| binary_search | 41 | G1–G41, including the five `sorted([…])` preconditions | — |
| cross_item_capture | 2 | G1 | G2: lemma `l` requires `forall i, x == i` |
| factorial | 9 | G1–G4, G6–G9 | G5: `n * r` overflows, since the callee ensures only `r ≥ 1` |
| faults | 27 | G15–G27 | G1–G14: each faulting operation without a contract |
| get_or_zero (A1 §10) | 4 | G1–G4 | — |
| guarded_recursion | 2 | G1–G2 | — |
| keep_slice | 3 | G1–G3 | — |
| ledger_sum | 3 | G1–G3 | — |
| search_sorted | 2 | G1–G2 | — |
| touch_slice | 16 | G1–G16 | — |
| transfer | 25 | G1–G25 | — |
| unused_recursive_let (Defs rejected) | 2 | G2 | G1: the self-call `f(n)` owes `n < n` |
| used_recursive_let | 2 | G1–G2 | — |
| wildcard_match_self_call (Defs rejected) | 2 | G2 | G1: the scrutinee call `f(n)` owes `n < n` |

The closest margins are binary_search G14 and G16, the invariants carried across the midpoint step. Each needs 50,000 to 75,000 of its 100,000-heartbeat budget.

## Conformance coverage

`tests/generated/MakotoPkg/{Defs,Goals}.lean` are stand-alone generated-shaped fixtures. The runner checks their prologues, declaration separators and footers against A1 §1, and compares the §3 declarations, §7 examples and both §10 goals against the appendix bytes. It also elaborates a pair of empty modules with one extra LF between prologue and footer. Every generated module must produce zero diagnostics with exactly `-DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096`. This includes the 256-arm word match. The test checks both boundary arms and both out-of-range defaults.

`tests/generated/Descent.lean` checks the ordinary raw-descent claims independently of definition admission. `ukehi_auto` closes G9–12 for sum, guarded factorial and both lexicographic calls. It closes G14 and G16 for the descending siblings in the rejected functions and G17–23 for the kept let, integer match, three short-circuit operators and both bounded quantifiers. G13 and G15 each have a failed portfolio attempt and a checked counterexample. G16 retains the sole wildcard arm's explicit tag fact `True`. The scrutinee call precedes that fact.

`tests/generated/Unfolding.lean` checks source equations through both `ukehi_auto` and `ukehi_unfold`. The runner also compiles ten producer wrappers in fresh environments, including a multiline script. Each wrapper declares `MakotoEvidence.ev`.

`tests/Shapes.lean` states 15 goals in the shape Ukehi emits for writes, joins, literals and existentials. They exercise the real-goal steps above. `ukehi_auto` closes 11. Four rejected variants stay open with checked counterexamples: an unsorted literal, `exists |x: nat| x + 1 == 0`, a loop that writes `v + 1` where the invariant needs `v`, and an index range that admits `len a`. In `tests/Portfolio.lean`, backward chaining now closes the eleven-binder goal whose target is the conclusion of its hypothesis. The tuple-budget regression therefore needs its instance as an arithmetic fact.

The seven package fixtures cover 80 selected obligations for representative Core paths. Goal numbers are local to each fixture. The portfolio closes 68 automatically, five use explicit scripts, and seven have checked counterexamples. A negative source example proves the proposed outcome violates the contract. A rejected mutation has a false verification goal.

| Package | Closed by `ukehi_auto` | Explicit script | Rejected mutation |
| --- | --- | --- | --- |
| Search | G1, G20–21, G23–29, G31–32. Includes midpoint bounds, both quantified exclusion assertions, joined invariants and termination. | — | G30 leaves the interval unchanged. |
| Transfer | G1–12. Covers both failure paths, arithmetic bounds, success, conservation, examples and a caller with two write-backs. | — | G13 debits before the failed credit check. |
| Codec | G1–3, G5–9. Executable functions meet the pure models. The caller uses distinct call results. | G4 decomposes a two-byte list to prove the reverse round trip. | G10 swaps the decoder's byte positions. |
| Fill | G1–4, G6–10, G12–14. Covers the write bound, the frame, example well-formedness and both range endpoints. | G11 supplies a witness against a proposed outcome. `ukehi_auto` now also closes it with the literal instances. | G5 attempts a write at the slice length. |
| Divrem | G1–4, G6, G8–15. Covers both Option-returning functions, their shared pure truncation model, the success and failure paths and signed examples. | G5 uses truncating division lemmas for reconstruction, magnitude and sign. | G7 drops the signed overflow guard. |
| Mask | G1–4. Includes the XOR model and its involution. | — | G5 uses OR. |
| Ledger | G1, G3, G5, G7–10. Includes both failure paths, frame, unchanged sums and the recursive call domain. | G2 applies the induction-proved sum update twice. G4 specializes the induction result to a closed example. | G6 credits one unit too many on a non-overflowing input. |

`tests/Encoding.lean` checks historical versions and guarded joins, early returns, nested `w0`/`w1` guards, typed binders, shadowed payloads, the historical binder of a joined ghost arm, shifts, unsigned division and successive mutable calls. It also checks a binder-free repeated assertion with a retained `True` hypothesis, a refinement subject `self0` and a parameterless assertion with an opened range binder. A counterexample at distinct indices checks that a cross-item binder collision is renamed to `z0`.

The audit runs in a fresh process per fixture or wrapper. It collects dependencies through theorem bodies, checks the kernel's allowed set of `propext`, `Quot.sound` and `Classical.choice`, and checks the kinds and safety of reachable auxiliary declarations. Separate generated modules give the wrapper audit the actual base import graph. The package fixtures combine representative definitions and proofs in one module and their generated-style definitions are included in the auxiliary walk. Serialized A2 export and replay belong to Saniwa.

## Parallel maps and scalar fallback

The [caller audit](audit/parallel_guards.sh) checks the initial loop index,
the declarations and the slice bounds emitted by the compiler. The
[shift audit](audit/parallel_shift_guards.sh) uses a [Makoto reader](audit/shift/src/main.mkt)
to extract plans from emitted C and compare its execution with the scalar
result at 8, 16, 32 and 64 bits. Lean checks every plan and its counterexamples.
Controls change the caller, shift bound,
argument order and mask. The [fallback audit](audit/parallel/fallback.sh)
checks the individual stores and fault outcomes for one and two input
streams. Run `bash formal/lean/check.sh` from the repository root for
these checks and the [lane](audit/parallel_lanes.sh) and
[dispatch](audit/parallel_dispatch.sh) proofs.

The [Makoto reader](audit/parallel/src/main.mkt) checks the C emitted in
ordinary and release modes, decodes fault messages and reconstructs the
Lean definitions. It also computes the scalar reference for all 680 callback
ranges. The C harness records the actual memory after each call. The audit
passes the observed differences to Lean and replays the resulting theorems
with `leanchecker`.

Run `formal/lean/audit/parallel_lanes.sh --work-dir /path/to/new-directory`
to retain the emitted C, Ukehi declarations, observed buffers, control
diagnostics and Lean modules. The launcher needs Kamotsu from this checkout,
jq, a C compiler and the pinned Lean toolchain. It takes `makotoc` from
`MAKOTOC` or PATH unless you supply `--makotoc FILE`, and builds the
publication observer from the Makoto sources of this checkout unless you
supply `--observer FILE`.
Use matching revisions of both executables.

Each retained `runtime/inputs1`, `runtime/inputs2`, `fixed/inputs1` and
`fixed/inputs2` directory has a `Stores.lean` proof and a
`ControlWitnesses.lean` file with concrete differences. The audit requires
both the rejection of a changed store equation and an independently checked
word that distinguishes the changed computation. The
[pipeline controls](audit/parallel/pipeline.sh) also check the location and
diagnostic of the first proof failure for a changed guard or worker.

This reader supports the specific emitted map, integer helpers and grouped
local declarations. Its [source contracts](audit/parallel/src/scan.spec.mkt)
cover bounds and decimal spelling. The C-to-Lean translation and the host C
compiler remain trusted. The range probe uses a little-endian, 64-bit host
and a dispatch stub that executes workers in reverse order.

## Grouped CRC64 copies on ARM64

The source audit checks the eight-lane helper, including the 128-byte snapshot, compiler fence, conditional copy and lane indices. It checks both calls and their pointer and length updates in the 256-byte stride. The [memory and lane proofs](audit/Crc64Copy.lean) show that, when the full 256-byte source and destination ranges are disjoint, the two stores copy the original bytes, preserve memory outside the destination and feed each lane its original block. They reuse the checked CRC64 polynomial coefficients. The ordinary gate replays the proof with leanchecker. The model assumes valid, stable buffers with representable addresses and the target’s byte order and intrinsic semantics. The C compiler remains trusted.

## Short CRC64 tails on ARM64

The [source audit](audit/Crc64Source.lean) checks the entry guard, the eight-byte case, and both overlapping word offsets, shifts, seed operands and the fold coefficient for 9–15 bytes. Lean proves that both read windows lie within the input, the shift counts fit the word width, and the checksum equals the wire recurrence for every starting register. With disjoint source and destination buffers, the two stores agree in their overlap and copy exactly the original input. The gate checks the scalar suffix fallback and independently replays the proof with leanchecker. The model assumes valid buffers and the specified little-endian, memory-copy and carry-less multiplication semantics.

## Norito literal CRC-16

The native CRC-16 audit proves the slicing-by-four tables and 128-bit carry-less products equal the eight MSB-first bit steps with polynomial `0x1021`. The block proof covers seed placement, wire byte order, any number of complete blocks and the final tail. The C source check regenerates the table basis, compares all 1,024 entries and checks the table loops, PMULL and PCLMULQDQ expressions, seed and tail against the model. The ordinary `check.sh` gate includes these checks and independent kernel replay.

To compare the native proof with the actual package contract and the Rust reference, run the following from the Makoto repository root. The command regenerates the selected package’s Lean definitions in a temporary directory with the [obligation generator](audit/Norito/checksum/definitions/main.mkt) and runs leanchecker on the resulting proof. It builds the generator with `makoto-seed` from `MAKOTO_TOOLS` (default `target/toolchain`). `CHECKSUM_DEFINITIONS` names a built one instead.

```sh
formal/lean/audit/check_norito_crc16.sh --package libraries/norito --iroha ../iroha
```

The [Makoto checker](audit/Norito/checksum/src/main.mkt) checks the two literal constants and the length and SHA-256 of the function body after removing whitespace and comments. The external Iroha check requires the original 241 normalized bytes. Run `formal/lean/audit/Norito/checksum/check.sh` with Kamotsu alone for four known answers, 13 source mutations and both definition digests. These controls use a separately pinned [Makoto fixture](audit/Norito/checksum/fixture.mkt). The external check must reject it.

The [CRC64 contract check](../native/crc64_contract.sh) accepts the same `--package` argument and can save the exact definitions checked by Lean with `--retain-definitions FILE`.

The theorem identifies Norito’s generated `literal::crc` for every byte list, including a tag, the colon byte and a body. The Rust check compares the complete checksum function and its parameters with that recurrence. The compiled C implementation relies on the target’s fixed-width operations, byte ordering, intrinsic semantics and C compiler. Checked native tests exercise those implementation assumptions. The public parser and formatter retain their own package contracts.

## Linked Norito ARM64 verification

The [native verification guide](../native/README.md) covers the checks on the linked Mach-O library and the exact executable used for the prevalidated String benchmark. Its report distinguishes package-wide stack and control-flow invariants from the functional proofs available for each entry.

## A1 wording

A1 §6.2 specifies both Boolean arm tests. The decision-instance list in §7 mentions “tests `b = true`”. The false-first Boolean fixture uses Lean's structural instance for `b = false` and checks the value of each arm. Writing “tests `b = true` and `b = false`” in §7 would make that instance choice explicit. All tested positive A1 forms elaborate on the pinned toolchain.
