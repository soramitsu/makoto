# Checked control paths at decoder returns

[SemanticsLink.steps](SemanticsLink.lean) replaces the decoder's call-graph premise with a returning `SemanticsFlow.Prefix` on the target's actual projected control-flow program. It proves the [wrapper result](SemanticsDecodeAll.lean) for any initial projected world, depth and observation count under the remaining `Laws`. See [ordered decoder composition](semantics_decode.md) for the wrapper and machine projections.

## What is checked

The [host](semantics_link.py) reconstructs the LLVM symbol order from the pinned `armv9.ll` and checks the symbol digest. The [Makoto reader](flow_paths/src/main.mkt) compares every `Proc` record to the header of `flow.bin`. The file `index.json` records each selected symbol's original ordinal, byte range, body digest and size. The reader decodes the exact blocks in that range, with the original successor ordering, reset masks, operations, calls and exception tests. It follows call indices transitively before replacing references by the summaries used in [SemanticsCheck](SemanticsCheck.lean).

| Population | Checked quantity |
| --- | ---: |
| Names in `InnerExitIndex.names` | 872 |
| Execution names among them | 199 |
| Call sites using an unchecked return | 398 |
| Additional generated definitions reached by calls | 65 |
| External leaf symbols reached | 89 |
| Total generated definitions with kernel validation | 937 |
| Basic blocks | 13,067 |
| Operations | 41,146 |
| Calls | 20,109 |
| Scratch resets | 6,373 |
| Scratch uses | 13,001 |

Each generated `Entry` contains a kernel proof of `validate` for its entire block array. The large empty-mask tables use [flatValid](SemanticsLinkCode.lean), which proves the original validation result from a linear scan and destination bounds. The kernel checks the root names in order against the original 872 entries and establishes a positive rank, decoder reachability and a clear risk bit for every selected definition.

The [frames theorem](SemanticsFrames.lean) applies to this checked environment. `noPending` excludes a pending flag at every point of any such path starting clear, including during nested calls. `projected` uses this consequence to derive `InnerReturns.Run.empty`. `tracked` considers only the transitions the projected CPU actually invokes. `unchanged` proves by definitional equality that restricting the proof relation leaves both handlers unchanged.

## What remains assumed

The `trace` field of `Laws` asks for a path starting clear and returning with the actual observed post-call bit for each selected unchecked execution target and input. The bit may be either Boolean value in the premise. Its equality to the clear starting bit follows from the validated program. Proving path existence from arbitrary concrete C or machine-code execution remains open. Calls with a checked return can still raise exceptions.

`Prefix` uses nondeterministic data branches, admits callees with the same summary inside the selected environment and treats rank-zero external calls as preserving the bit. The LLVM reader and projection are trusted. The theorem retains state loading, clear entry, actual call membership, body refinement and cleanup laws. It does not establish that any particular runtime realizes those laws or that every invocation terminates.

## Port comparison

Run the generated fixture from the repository root with Kamotsu built
from this checkout. It exercises the complete table sizes, a 129-bit
incoming mask, nested calls and damaged inputs.

```sh
sh formal/native/reconciliation/flow_paths/test.sh
```

Both readers rejected the local LLVM extraction, which reached 858
roots and 90 external functions. A separate controlled input added 14
synthetic roots and redirected calls to one external symbol in three
bodies to a symbol with the same summary. This reached the issued
population sizes. Both readers agreed on 16 valid inputs and 45
refusals. All 1,309,787 bytes of the 35 generated modules matched.
Makoto also rejected two damaged templates.

Lean and `leanchecker` replayed 41 modules, including a reduced
`ExitIndex` fixture. The proof log audit checked 56 declarations in
the other 40 modules, including 37 from the generated modules.
Lean rejected twelve false claims and a changed operation in the
first block. The host comparison matched 39 files and 14 refusals
using stand-in parent records and logs. The complete 290-module
replay requires the qualified inputs below.

## Reproduction

Run the portable check from the repository root. It authenticates the parent records and the sealed linked proof, independently recovers the LLVM summary table and regenerates the block arrays without executing Lean.

```sh
e=target/services-02
res="$e/qualification-semantics-20261222"
d=formal/native/reconciliation
python3.12 -OBS "$d/semantics_link.py" \
  --semantics "$res" --integrated "$e/qualification-integrated-20261222" \
  --archive "$res/link"
```

For a fresh check use Lean 4.30.0 and its `leanchecker`. The replay includes the 249 decoder modules, four flow modules and 37 new modules with 47 audited declarations. It checks 12 false claims covering the wrong symbol, index, risk, decoder mode, raise, catch, throwing call, uninitialized use, bad destinations and invalid empty-mask certificates.

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/semantics_link.py" \
  --semantics "$res" --integrated "$e/qualification-integrated-20261222" \
  --packet "$e/qualification-sail-20261221" \
  --arm "$e/qualification-dispatch-20261221/arm64" \
  --lean-bin "$(lean --print-prefix)/bin" --jobs 3 --out "$work/link"
```
