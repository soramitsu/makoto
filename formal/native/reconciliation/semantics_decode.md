# Ordered decoder composition

[SemanticsDecodeAll.lean](SemanticsDecodeAll.lean) joins the patched wrappers, all 19 dispatch groups and the projected invocation and cleanup semantics. `decoded` starts at a generated dispatch hit. `wrappers` quantifies over wrapper depth, every procedure, argument list and starting world. `steps` gives the same list of outcomes at every finite observation bound. This includes faults, stops, retries, signed SEE changes, contract boundaries and exhausted wrapper depth. An outside result never counts as a successful step.

## Reproduce

From the repository root with the qualified inputs present, run

```sh
e=target/services-02
d=formal/native/reconciliation
python3.12 -OBS "$d/semantics_decode.py" \
  --packet "$e/qualification-sail-20261221" \
  --arm "$e/qualification-dispatch-20261221/arm64" \
  --integrated "$e/qualification-integrated-20261222" \
  --archive "$e/qualification-semantics-20261222/decode"
```

Archive mode authenticates the parent packets, rebuilds the source and C dispatch projections, regenerates the proof sources and checks the sealed report and file set without Lean. For a fresh kernel run use

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/semantics_decode.py" \
  --packet "$e/qualification-sail-20261221" \
  --arm "$e/qualification-dispatch-20261221/arm64" \
  --integrated "$e/qualification-integrated-20261222" \
  --lean-bin "$(lean --print-prefix)/bin" --jobs 3 --out "$work/decode"
```

Use Python 3.12 and Lean 4.30.0 with `leanchecker`. The fresh run checks 230 parent modules and 19 new modules. The 83 new declaration reports admit only the ordinary kernel dependencies `propext`, `Classical.choice` and `Quot.sound`. Eleven false claims exercise a shifted inner index, a swapped terminal, a missing IT dependency, equality at the SEE threshold, oversized encodings, the Thumb split and incorrect fault tags. The control run requires a false proposition diagnostic for each claim.

## Scope

* The raw Sail and provisional policy C readers regenerate the same 70 dispatch modules used by the earlier wrapper proof. Dispatch compares ordered matches, exclusions, nested tests, post-match constraints, fallthrough, location strings and positional arguments for arbitrary input words and signed SEE. Selection covers all 3,939 numbered clauses including unreachable and constrained entries.
* [SemanticsDecodeIndex.lean](SemanticsDecodeIndex.lean) checks the generated index hints against the real tables in 44 pieces. A successful selection has an eligible row, rejected prefix, strict SEE advance and checked fields. The split has 30 terminal names and 3,909 inner decoder names. Terminal execution uses the existing 768-entry predicate tables. [SemanticsDecodeRoute.lean](SemanticsDecodeRoute.lean) obtains the selected inner index by name. The 24 IT-dependent cases derive the normal T16 fetch witness from the group, the clause tests and the input width.
* [SemanticsDecodeBody.lean](SemanticsDecodeBody.lean) runs the two early paths and the two operand evaluators separately. For a reached call it proves availability of the site, identical arguments, and the projected post-state and fault after the actual return program. The parent inventory covers 11,235 call sites and 2,573 execution targets. `complete_both` excludes a missing entry, failed operand lookup or absent return program at this point.
* [SemanticsDecodeStep.lean](SemanticsDecodeStep.lean) threads the ISA, PC, word, positional arguments and updated world into the bodies. The continuation preserves writes on a throw and converts assertions to contract boundaries. The actual wrapper programs consume the resulting events. A thrown See carries the supplied payload and can re-enter the ordered decoder.

## Assumptions and remaining work

The theorem concerns the reconstructed semantics. It uses trusted source readers and the provisional policy packet. It assumes a shared projection of wrapper state into the inner machine, feature views, external handlers, fault payload encoding and writeback. The projection installs the opcode and derives AArch32 mode from the ISA. Inputs to nonterminal instructions outside the declared 16- or 32-bit word width produce a contract boundary in this projection. Deriving that width for every physical fetch and proving the state adapters against raw C storage remain open.

`Ready` requires the selected targets' body refinement, call transition, clean entry, preservation under cleanup and exception tracking for the closed graph. It permits private C state, but models returning calls with a deterministic transition. This leaves execution-body correctness, divergence, memory effects, compiler correctness and the concrete Sail and C runtime relations to separate proofs. Equality of all bounded traces alone does not establish termination.
