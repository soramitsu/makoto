# Sail and generated C step control

The certificate follows one Arm v9.4-A step through the fetch and execution wrappers to the actual instruction decoder call, then through retirement, exception handling and cycle end. It has two distinct C inputs.

| C program | Bytes | SHA-256 | Result |
| --- | ---: | --- | --- |
| Sail 0.19 output | 162,046,875 | `ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748` | Agreement on runs that pass the execution guards |
| Private copy with two local edits | 162,047,050 | `dfca2f7acb0fdc5a834a1008ea01697594e09b8db6a576d56fbb6d264025e887` | Unconditional equality of the two open wrapper interpreters |

Both statements use the same abstract meanings for external helpers. The second statement is specific to the derived emission. The installed compiler, generated file, upstream model and recorded retail run remain unchanged.

[An additional reset experiment](dispatch-pending.md) reaches the unmatched
catch through actual A32 and T32 instructions. The scripted SError example
and those constrained-unpredictable throws have different constructors.

## Reproduce

Run from `formal/native/reconciliation`. Set `arm` to the pinned `arm-v9.4-a` directory containing `src`, `lib` to the build's Sail runtime `lib` directory, `lean_bin` to Lean 4.30.0's `bin`, `gmp` to the GMP prefix, and `work` to a private workspace. Each proof command creates a new directory.

```bash
export KAMOTSU="$PWD/../../../target/makoto/bin/kamotsu"
sh top_probes/test.sh
sh wrapper_repair/test.sh
model="$arm/c/armv9.c"
common=(--arm "$arm" --model "$model" --lean-bin "$lean_bin")
native=(--native-runtime "$lib" --gmp "$gmp" --clang /usr/bin/clang)
sh top_control.sh "${common[@]}" "${native[@]}" --output "$work/raw"
sh top_control.sh "${common[@]}" "${native[@]}" --corrected --output "$work/corrected"
sh top_compare.sh --raw "$work/raw" --corrected "$work/corrected" \
  --output "$work/comparison.json"
```

Omit the native arguments for the source and proof checks alone. To replay archived observations without compiling C, supply `--native-trace PATH/native.txt` in place of the native arguments, preserving the choice of `--corrected`. This mode checks the observations against the extracted interpreter. It cannot establish who produced the trace. The standalone depth check can also be repeated against the five pinned Lean input files.

```bash
sh top_depth.sh --corrected "$work/corrected" \
  --lean-bin "$lean_bin" --output "$work/depth"
```

The [Makoto depth checker](wrapper_depth/src/main.mkt) verifies the five
module digests and emits the commands and theorem queries. The launcher
invokes the local Lean tools and captures their output. The checker then
verifies all ten ordered axiom reports. The two wrapper readers and the
standalone checker share [the module hashes and theorem order](top_depth.json).
The historical archive checks authenticate the original reader bytes,
compare both lists in order and reconstruct the depth changes in the
two original imports. The variant check pins that intermediate driver.
Both checks also pin each file of this checkout that now replays the
proof: `top_control.sh`, `step_host.sh`, `proof_host.sh` and the
`step_control` package with its plans. The variant check adds
`top_variant.sh`. A changed, missing or additional file is refused. The
Python drivers that these files replaced may be missing, but a changed
copy is refused as before. The pins are in
[current.mkt](wrapper_depth/src/current.mkt). The archive checks never
execute archived scripts.

Run `sh wrapper_depth/test.sh` with Kamotsu and jq for a fixture replay.
It checks the command log and theorem dependencies without invoking Lean.
`--archive ISSUED LAST` takes the same two folders as the test of the
[archive reader](wrapper_records/README.md). It also changes and removes
each pinned file, adds others and expects a refusal.
In the full port comparison, the two generated modules were reconstructed
from the pinned Sail sources and matched the original module digests.
The Lean 4.30 run matched the original 13-command log and
`report.json` (SHA-256
`85fecf77ade78f3d50f2e63ae17505539b441bdfb6235b1eacafaa3d12154d76`).

The corrected packet records `correction.patch`. To inspect the actual derived file, use a fresh directory and verify its digest against the second row above.

```bash
copy=$(mktemp -d)
cp "$model" "$copy/armv9.c"
patch -s -d "$copy" -p1 < "$work/corrected/correction.patch"
shasum -a 256 "$copy/armv9.c"
```

## What the checker sees

The [step control reader](step_control/README.md) reads complete function bodies using the restricted expression grammar in `std::sail_syntax`. The source control graph uses lexical exception handlers. Each handler runs with the enclosing exception destination, so a second SEE from a retry escapes the first handler. The C reader resolves the actual forward gotos and labels. [`lower`](step_control/src/lower.mkt) follows both results of conditional tests and both normal and exceptional returns of potentially throwing calls. It tracks local and scratch bindings, the pending flag, exception discriminators, tuple accesses, helper results and register effects. The case labels for the four instruction encodings and four selected exception predicate bodies are checked in the pinned inputs.

The fourteen wrappers cover `step_model`, `__TopLevel`, `__CycleEnd`, `__InstructionExecute`, `__CheckForEmulatorTermination`, `__FetchInstr`, `__DefaultCond`, `__SetThisInstrDetails`, `__DecodeExecute`, `__TryDecodeExecute`, `ExecuteA64`, `ExecuteA32`, `ExecuteT16` and `ExecuteT32__1`. The readback checks 55 C definition signatures, including 41 external callbacks. The event trees preserve symbols, argument order, observable writes and exception payloads. Fetch checks the A64 four-byte read at the live PC and the A32, T16 and T32 fetch paths, including the second halfword address and concatenation order.

| Parsed program | Forward graph instructions | Reached in symbolic traversal |
| --- | ---: | ---: |
| Sail | 187 | 179 |
| Generated C | 835 | 756 |
| Derived C | 839 | 760 |

These are counts after grammar lowering. They include inserted control edges and unreachable return tails. They do not measure architectural instruction coverage. The original pair uses 335 shared tree nodes. The corrected C has 219 nodes. See `spans.json`, `bindings.json`, `trees.json` and the corresponding corrected files.

## Proof boundary

[`TopControl.lean`](TopControl.lean) interprets a tree over registers, a signed SEE, and an arbitrary auxiliary state. Calls may change the whole state, record observations, return values, stop or throw. A function's answer index names a completed call in that activation. The four decoder calls carry `[pc, word]`. The linking theorem takes equality of the two decode functions for every instruction set, word and signed SEE. It passes the selected SEE and the resulting body or exception description to a common continuation, with the original PC and opcode. This keeps decoder choice separate from executing the selected handler.

* The generated `TopWrappers.lean` establishes `same` by kernel reduction. [`TopPaths.lean`](TopPaths.lean) gives `correspondence` and `dispatch_correspondence` for the original C. The premise `Covered` concerns the actual guarded run. Successful returns, propagated faults and stops are covered. An outside result identifies a boundary.
* [`TopRepair.lean`](TopRepair.lean) proves that exposing the two PC choices and removing the identity marker for Sail propagation preserves the interpreter. The generated `TopCorrected.lean` proves `repaired_eq`, `unrestricted` and `corrected_dispatch`. These equalities hold for every internal budget, entry, argument list, world and common callback interpretation. They include matching outside results.
* [`TopDepth.lean`](TopDepth.lean) proves that all four programs have a strictly descending internal call order. Seven levels suffice and give the same result at every larger depth, provided external helpers never report the wrapper depth limit themselves. A halt-state change between entry and execution reaches the internal detail setter. Six levels fail on that example and seven complete it.
* `TopPaths` also proves the nonhalted A64 call with an arbitrary decoder result. Its scripted event witnesses range over arbitrary PCs, words, branch destinations and signed retry SEE values. They verify the reset transition, pipe bit, memory arguments, PMU order, branch handling, exactly one retry, repeated SEE fault handling, both SError families and uncaught propagation.

The source and C readers, extraction into the trees, helper classification and primitive meanings remain trusted. The semantics chooses the generated defaults for undefined initial locals and the unassigned interrupt request field. It treats exception payloads as abstract values and terminal diagnostics as a stop. Register values, bit widths, descriptor values and helper replies must represent the corresponding language values for a concrete interpretation. A throw from a callback classified as nonthrowing is outside the contract. Heap lifetimes, compiler correctness, arbitrary C behavior, runtime implementation, MMU and memory translation, interrupts and instruction handler bodies are separate obligations. This result alone does not establish complete ISA or release-code equivalence.

## Two differences and their correction

1. The source advances an untaken sequential instruction by `DIV(ThisInstrLength(), 8)`. A T16 encoding selects two bytes. The original C uses four. The original comparison guards only when this sequential update is reached with T16. The [Makoto repair reader](wrapper_repair/README.md) selects two or four using the current `z__ThisInstrEnc` before the existing 64-bit addition.
2. An unmatched exception in the instruction try block restores `have_exception` in C, then falls through an unassigned unit copy toward `SPEPostExecution`. Sail propagates directly. The original comparison stops at the unassigned read. It makes no prediction about native behavior after that point. The derived C jumps to the existing exception return immediately after restoring the flag. It bypasses both the copy and the post hook. Matched exceptions and normal returns retain their original control paths.

The correction requires exact anchors, checks the reverse edit and digest, and rereads the derived definitions. Both individual rollback variants must fail the unrestricted equality proof.

## Native observations and controls

The [Makoto probe reader](top_probes/README.md) instruments a private copy of the model and turns the observed calls into Lean equalities. The wrapper host invokes Clang with the pinned Sail runtime. Around each selected wrapper, temporary preprocessor aliases direct its external references to scripted callbacks. The wrapper body bytes remain intact. The original generated exception constructors, predicates, conversions, control statements and scratch state run natively. The descriptor token 73 represents the callback's checked descriptor fields. [`top_probe.h`](top_probe.h) drives the scenarios. These tests exercise real wrapper statements with scripted responses, independently of the long retail recording.

| Native probes | Scenarios | Callback events | A64 decoder attempts | Named proof checks |
| --- | ---: | ---: | ---: | ---: |
| Original C | 10 | 198 | 6 | 28 |
| Derived C | 11 | 221 | 7 | 48 |

The shared trials cover wraparound, a taken branch, SEE retry and repeated SEE, A64 and A32 SError handling, uncaught propagation, T16, T32 and A32. Nine trials have identical bytes. The T16 final PC changes from 4100 to 4098 at entry PC 4096. The extra derived trial injects SError from the decoder and observes the physical handler with payload one, no post hook, and unchanged PC. Only the corrected model runs that explicit pending-fault probe.

`TopProbe.lean` rechecks captured events and outcomes by reduction. `lean.json` records Lean and leanchecker runs, the axiom inventory and required negative proof failures. The harness rejects 34 source and C mutations after authentication. It also requires Lean to reject a changed A64 callee and a false captured SError argument. [`top_compare.sh`](top_compare.sh) verifies paired packet member digests and reconstructed trace bytes, and rejects five trace changes. The reports retain the emission and instrumentation identities separately.
