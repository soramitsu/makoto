# Native receipts for scalar Core verification conditions

`calls_from_bytes` lives in the namespace
`Makoto.S1.CoreVC.Native`. It proves the ranked call table's `Calls.Checked`
property from a checked projection of the Core bytes, exact inventory
regeneration, and one ordered native receipt derivation per raw goal.
`Native.from_bytes` applies the same bridge to the call-free table.
Neither theorem takes `Bridge.Valid` as a premise.

## Reproduction

Use Lean 4.30.0 with `leanchecker` and the
[Makoto toolchain](README.md#reproduce) built from the same source snapshot.
The [proof observer](../../../../toolchain/nativeproof/observe/main.mkt) reports
what the production verifier reads and computes for one receipt.
The [driver](corevc_native.sh) builds the [receipt reader](../../../native/s1_scalar/README.md)
and [Makoto renderer](render/README.md#direct-receipts) in a temporary directory.
To reuse a checked renderer, set `S1_RENDER_DRIVER` to its absolute path.
Export `KAMOTSU` for the independent Core reader.

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
MAKOTO_SEED="$PWD/target/toolchain/makoto-seed" \
  sh toolchain/nativeproof/observe/build.sh "$PROOF_OBSERVE"
bash formal/lean/audit/S1/corevc_native.sh \
  --kamotsu "$KAMOTSU" --harness "$PROOF_OBSERVE" --output "$NEW_DIRECTORY"
```

`PROOF_OBSERVE` names a new file. The output directory
must be new. From a clean directory the driver builds the transitive import
closure and invokes `leanchecker` after each Lean compilation. To reuse a
previously checked private closure, add `--reuse-imports DIRECTORY`. That mode
requires each prerequisite's source to match the adjacent source of the
cached object byte for byte. Only use an already verified, trusted cache.
The four bridge modules and seven fresh observations always get compiled
and checked again. The recorded run reused 158 previously built prerequisites.

The recorded arm64 macOS run used the former Rust programs, the frozen compiler
`397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3`
and test executable
`1220c484d8caa4f12ca9ef2a532d71cf099b7448460c4d3e6f7e9f15138c8cbd`.
Both ordinary and locked builds had witness caching disabled, one worker and
an empty tool path. Both independent verifies accepted. The lock, executable,
Ofuda and evidence bytes matched. The tagged identity of the unreviewed Ofuda was
`sha256:ea7fe74029829150feec21a6fd603cb4ac83f393b0ccc963aef119628e96bdb3`.
The 6,574-byte Core projection had identity
`sha256:b5fcc4a83b37b1a00ccb3521dbd5fbe84b9893bcd11d047dd7e82b088c0ed8cc`.

## Coverage

The [compact fixture](core_vc_calls/minimum.mkt) takes both branches through
`minimum → lower → widen`. Its empty entry point does not invoke these
procedures. The ranked table theorem covers every admitted argument to
every ordinary procedure. It gives a return satisfying the emitted contract,
with the same answer for both checked and erased precondition calls at
sufficient budgets. The source has no contract specifying the mathematical
minimum. Only `widen` has a return equation.

| Raw obligation | Premises | Branches | Signed rows | Evidence bytes |
| --- | ---: | ---: | ---: | ---: |
| `main::minimum#s3.precondition.1` | 6 | 1 | 10 | 287 |
| `main::minimum#s5.precondition.1` | 6 | 1 | 1 | 269 |
| `main::widen#s0.overflow.1` | 1 | 2 | 7 | 277 |
| `main::widen#s1.postcondition.1` | 3 | 1 | 1 | 268 |
| Total | 16 | 5 | 19 | 1,101 |

## Proof boundary

* `CoreVCNativeTerm.lean` proves evaluation correspondence for all assignments.
  A Boolean binder must have code zero or one. Its value is transported as
  Boolean data, separately from a logical proposition.
* `CoreVCNativeLink.lean` checks variable occurrences against original numeric
  declaration IDs by position. It preserves both argument trees, explicit
  `decide`, signed literals within i128, negation, addition, subtraction,
  multiplication, comparisons, Boolean equality and logical connectives.
  The list relation requires all hypotheses in order. Unsupported arithmetic
  can still fail the native affine preparation.
* `CoreVCNative.lean` uses the canonical typed reader, unprepared
  `makoto-linear/4` routing, direct regeneration and
  `MixedReceipt.checked_bytes`. It derives `Goal.valid`, then `Valid` for
  arbitrary finite inventories and the two Core table conclusions.
* `CoreVCNativeReplay.lean` proves that structural stable insertion sort
  produces exactly the original merge-sorted sparse columns, and that
  factored replay with the same packed matrices gives the same verdict.
  This enables kernel reduction of the concrete replay. The first
  precondition suggests an early stop at ten rows. The coverage theorem
  allows arbitrary stopping hints. Each generated proof still checks the
  visit bound, equality with the observed packed rows and the interpreter
  result of the pinned checker for every selected matrix.
* The generated `CoreVCNativeExample.lean` joins the actual receipt proofs to
  the decoded Core projection. It rejects omission of the first receipt,
  a reversed precondition with a concrete counterexample, and a trailing
  byte. Each goal module checks a changed obligation ID. The conclusion's
  dependency audit allows only Lean's standard `propext`, `Classical.choice`
  and `Quot.sound`.

Two additional negative controls used separate package copies. Replacing
`x as int <= y as int` with a strict comparison in the contract for `lower`
left only `main::minimum#s5.precondition.1` open. Appending a space to the
first evidence file while keeping its original name made the external
verifier refuse the release at step 5 with `O0804`.

The outer observer and release verifier link the Ofuda, source statements,
binder spellings, supplied digests, canonical Core and checker pin. Lean
does not derive those hashes from the on-disk package. The proof covers
the represented scalar semantics, unprepared direct selector, and the
call-free, ranked, directly recursive and top-level loop tables.
Other profiles, arbitrary recursion and loop nesting, concurrent Core,
effects, source compilation and machine-code execution remain open.

## Direct receipts for calls, loops and recursion

Use the same frozen executables as above. Each output directory must be
new. The first command above builds Minimum. The commands below reuse
only its checked imports. Omit `--reuse-imports` to compile every import
from source. The locally recorded extensions used a trusted 158-module
prerequisite closure with byte comparisons. The build, independent
verify, locked build and second verify ran without Lean on the tool path.

```sh
s=formal/lean/audit/S1
work=$(mktemp -d)
for program in distance loop rec; do
  bash "$s/corevc_native.sh" --program "$program" \
    --kamotsu "$KAMOTSU" --harness "$PROOF_OBSERVE" \
    --reuse-imports "$NEW_DIRECTORY" --output "$work/$program"
done
bash "$s/corevc_native.sh" --inventory --kamotsu "$KAMOTSU" --checked "$work/distance" \
  --distance --report "$work/distance.json"
```

| Program | Core bytes | Receipts | Premises | Branches | Signed rows | Nonzero weights | Receipt bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum | 6,574 | 4 | 16 | 5 | 19 | 8 | 1,101 |
| Distance | 8,859 | 8 | 80 | 13 | 225 | 67 | 2,584 |
| Count | 5,496 | 6 | 76 | 11 | 253 | 37 | 2,108 |
| Climb | 6,751 | 7 | 86 | 16 | 319 | 74 | 2,497 |
| Total | 27,680 | 25 | 258 | 45 | 816 | 186 | 8,290 |

The production host forwards rows with nonzero weights to the embedded
checker. The projection still compares all 816 signed rows with the
generated matrices. The [short arithmetic proof](CoreVCNativeShort.lean)
proves that a successful short check gives the actual `CoreExec.observe`
result. It proves sufficiency only. Rejection by this test leaves other
paths and lower possible execution budgets undecided. The
[wire proof](CoreVCNativeShortWire.lean) uses the canonical encoder, typed
reader, unprepared selector, identities and all branches of the original
replay. The direct unaccelerated `bash corevc_native.sh --distance` run was
not used to certify the eight-goal table. The recorded Distance replay
compiled and kernel-checked 26 modules, including the generated observations.
A second replay matched all 184 sources and checked the assumptions
of all 79 short-path theorems, including private helpers and standalone
controls. The allowed set is `propext`, `Classical.choice` and `Quot.sound`.

The [Makoto proof generator](render/src/direct.mkt) uses the same example proofs
as the statement-based audits, changing the source of the checked-table
premise. No theorem about a printed goal is imported to discharge it.
The following conclusions hold in the modeled Core interpreters.

* [Distance](CoreVCCallExample.lean) computes the absolute difference
  for every pair of signed bytes. The extra `--distance` inventory check
  derives `Distance.exact_distance` using the eight native proofs.
* [Count](CoreVCLoopExample.lean) returns its input for all unsigned
  bytes, with a unique terminal frame and result. Six receipts cover
  invariant entry, preservation, termination, both overflow checks
  and the postcondition.
* [Climb](CoreVCRecExample.lean) returns `2*x+y` for all pairs of unsigned
  bytes. The two recursive sites use lexicographic descent. At one
  site the second component increases. The generated proof checks the
  two contradictory prefixes of lengths 11 and 13 against their actual
  goals. The hint can choose where to stop. Every emitted prefix still
  requires an accepted contradiction.

The recursive postcondition alone has six branches, with 30, 34, 16,
31, 35 and 17 rows of 18 signed entries each. The proof uses a scheduler
budget of 1,024 and a checker budget of 8,192. The smaller 256 and
4,096 settings do not suffice for this proof strategy.
[The indexed reduction](CoreVCNativeBatch.lean) checks every packed
branch separately. Equal lengths and a nonempty matrix list are
required before recombining them, so a truncated zip cannot succeed.
The Count run compiled and kernel-checked 34 modules and the Climb run
checked 37. Each used 158 byte-matched local prerequisites. The new
budgets apply only to these proof observations. The production checker
and receipt format are unchanged.

## Receipt order and execution

[The inventory proof](CoreVCNativeInventory.lean) decodes the ordered
sequence of payloads at a fixed proof base. Every payload identifies
the matching obligation and digest. A payload accepted twice has the
same base, ID and digest on the two readings. Since the formatted goal
list has unique IDs, the checked payload list has no duplicates. This
proof uses the actual decoded fields. It does not derive the outer
Ofuda digest from a raw proposition or require a collision assumption.

The `recursive` and `loops` conclusions compose the same direct evidence
rule with the [recursive](CORE-VC-REC.md) and [loop](CORE-VC-LOOP.md)
generators respectively. Given exact inventory agreement and an ordered
`Certified` derivation per original goal, these theorems prove unique
terminal outcomes for all admitted arguments to the ordinary procedures
in their respective domains. In the loop case this includes the parsed
sequence of segments. The concrete loop and recursion audits separately
prove their raw inventories from the released statements.

The [checked example](CoreVCNativeInventoryExample.lean) instantiates the
inventory theorem at the actual four receipts. It rules out swapping
the first two payloads, using the first twice, and accepting the same
bytes at a different base. Both ordering controls allow an arbitrary
remaining list. To reproduce, use the already checked local output of
the previous command.

```sh
bash formal/lean/audit/S1/corevc_native.sh --inventory --kamotsu "$KAMOTSU" \
  --checked "$NEW_DIRECTORY" --report /tmp/receipt-inventory.json
```

The [ordered proof](CoreVCNativeOrdered.lean) adds unique outcomes for
ranked calls, including any successful smaller-budget execution. It
also rules out any nontrivial permutation of the payloads that can be
certified against the same formatted goal list, even if the second
proof proposes another kernel and base. This does not imply unique
proof weights for a given goal.

The Minimum run reused 169 source-matched local imports and audited
15 conclusions. The Distance run reused 183 and audited 16, including
the exact return theorem. Both rechecked the extra modules with Lean
and `leanchecker`. Omit `--checked` to rebuild all imports for the
eleven general results. Only pass
a trusted local output directory. Regenerate the release observations
yourself before using a new set of proof objects.

## Rebuild the archived proofs without Rust

From the patched repository root, with Lean 4.30.0 and `leanchecker`
on the tool path, use the qualification archive rooted at `$bundle`.
Check the release bindings and run the two independent replays.

```sh
work=$(mktemp -d)
export KAMOTSU="${KAMOTSU:-kamotsu}"
python3.12 -OB "$bundle/check_results.py"
sh formal/lean/audit/S1/corevc_archive.sh \
  --bundle "$bundle" --jobs 4 --report "$work/direct.json"
sh formal/lean/audit/S1/corevc_archive.sh \
  --bundle "$bundle" --copy --jobs 3 --report "$work/fields.json"
cmp "$work/direct.json" "$bundle/cold/direct.json"
cmp "$work/fields.json" "$bundle/cold/fields.json"
```

The [offline replay](corevc_archive.sh) authenticates the ordered
filenames and source contents of the generated modules using the pins
in this checkout. It writes a fresh import tree and runs Lean and
`leanchecker` for each module. It never imports precompiled files from
the bundle. Modules independent of the observed table are built once
per run. Each table has a separate namespace on disk, so the names of
the generated programs cannot collide. The four scalar tables require
240 module builds, including 179 shared modules. The separate
[Copy proof](../NativeProof/FIELD-SLICES.md) requires 135 builds.
The two closures overlap.

The archive consistency check independently regenerates the source of
each specialized receipt proof using the checked-in readers, original
declarations, matrices and serialized evidence. The cold replay checks
these Lean proofs. Neither step executes the archived binary. Verifying
the release itself still needs the matching `kamotsu` and native host.
