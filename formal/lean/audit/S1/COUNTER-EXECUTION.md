# S1 execution of mixed scalar and slice procedures

[Counter.execution](CounterPacket.lean) takes one premise, successful
recognition of canonical Core bytes. It gives a unique projection and
[the checked result](CounterAll.lean) for every decoding of those bytes.
Its proof uses no statement file, certificate, matrix, sample argument
or measured execution trace.

## Two S1 programs with a shared dispatch

The [borrower projection](CounterGraph.lean) checks the nominal type
table and the complete procedure graph for `put`, `fan`, `relay`,
`dispatch` and the empty `main`. It keeps their original order, packs
entry 11 into slot 9 after removing the two scalar procedures and
checks the links back to all five original ordinals. The domain reads
the raw parameter IDs, local types and positive slice requirements.
The earlier sequence semantics give termination, a unique final frame,
success for every legal restoration order above the rank bound and
completion of finite cuts.

[The scalar reader](CounterRead.lean) checks the two private signatures,
the byte and 16-bit slots, precondition and postconditions, exact
operands, loop guards, conservation clauses, variants and jumps.
The accepted fragment allows an optional initial dispatch and arbitrary
finite sequences of further dispatches, conditional subtrees,
continues and the checked inner loop shape. Slots for guard tests are
consumed in order. Fuel limits parsing.

[The second S1 program](CounterCode.lean) uses the original scalar
ordinals 9 and 10. The body of `count` calls `step`, which calls
dispatch at 8. The caller resumes with the returned value and the
restored array. [The loop proof](CounterTotal.lean) checks strict
descent, byte subtraction, 16-bit addition and the conserved sum
through every branch and continue. [The inner loop proof](CounterWindow.lean)
shows that lowering its single pass to a branch preserves S1
observations in both directions under the invariant. This includes
cuts inside dispatch, faults and outward continues.

[The dispatch transition](CounterHeap.lean) runs the four-level
borrower simulation. Every invocation can choose a fresh permitted
order of writeback. The [bridge theorem](CounterAll.lean) proves that
a successful transition is equivalent to a complete return of the
borrower S1 program with exactly that root writeback. The update is
idempotent and includes the byte obtained from the other array
element. Scalar locals remain private across dispatch.

For every typed two-element array and every byte `n`, the counter
terminates, returns `n` with zero left and produces that exact array
update. The helper theorem covers every positive byte and returns
the predecessor with the same update. Every finite observed cut
completes to a return satisfying the corresponding promise. The
theorem also covers the real empty entry. Private procedures are
analyzed independently of reachability from main.

## Independent evidence observation

[Packet.sound](CounterPacket.lean) joins that Core-only result with a
separate [ordered evidence replay](CounterEvidence.lean). Core
regenerates the complete record definition block. The audit checks
canonical Ofuda and evidence bytes, tagged identities, ordered IDs,
classes, profiles, preparation flags, selectors, the base and the
exact evidence store. All observed matrices are replayed with the
compiled arithmetic checker at fuel 32768. Lean proves refutation of
every supplied matrix branch for all assignments of the recorded width.

The statement strings, classes, selectors and signed matrices come
from the production observations. Each statement is matched to its
goal digest. The replay does not establish in general that production
generated the right statements or that those matrices are the correct
translation of the statements. [The aggregate checker](AGGREGATE.md)
still rejects these packages. Its 34 accepted releases have a
separate regeneration theorem. These additional execution results
do not expand that count.

| Release | Ordinary declarations | Receipts | Matrix branches | Canonical Core edits refused |
| --- | ---: | ---: | ---: | ---: |
| Combined | 7 | 24 | 31 | 18 |
| Nested | 7 | 27 | 34 | 20 |
| Grouped choice | 7 | 29 | 37 | 21 |

The [VM controls](CounterVM.lean) cover both file orders, nine
package or reader edits per release, and 240 individual row edits.
Every receipt has its weights zeroed and canonically rewritten,
its matrix zeroed and its name changed in separate controls. All 59
Core mutations must parse, decode and canonicalize before the reader
refuses them. They include changed slice limits, reborrow paths,
call targets, guards, loop assertions, jumps and scalar operators.

## Replay

From the repository root, the archived comparison reconstructs source
hashes, parent evidence, observer inputs and controls without Lean.
Set `KAMOTSU` to a compiler from this checkout. The
[proof driver](../../../native/s1_counter_proof) regenerates the audit,
dependency walk and source inventory. The
[Makoto reader](../../../native/s1_counter/README.md) decodes the
compressed traces and recreates all 59 Core edits. The report also
identifies the original reader at revision
`75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f`.
The comparison reads that blob as data with `git show`. In an exported
tree, set `S1_HISTORICAL_SOURCE` to an export of that revision containing
`formal/lean/audit/S1/counter_inputs.py`.

```sh
e=target/services-02
set -- --bundle "$e/qualification-sail-20261221/s1" \
  --parent "$e/qualification-inner-20261221/s1" \
  --loans "$e/qualification-effects-20261221/s1" \
  --boxes "$e/qualification-effects-20261221/boxes" \
  --agreement "$e/qualification-effects-20261221/agreement" \
  --integrated "$e/qualification-integrated-20261222/core" \
  --dispatch "$e/qualification-dispatch-20261221/s1" \
  --aggregates "$e/qualification-concrete-20261222/core" \
  --recognized "$e/qualification-retry-20261221/recognized-release"
bash formal/lean/audit/S1/counter.sh "$@" \
  --archive "$e/qualification-concrete-20261222/core-counters"
```

Use Lean 4.30.0 for a fresh replay. The driver checks 275 parents and
9 new modules, audits 330 theorem declarations and verifies five
transitive dependency sets. An optional `--checked TREE` can reuse
the aggregate object directory. That mode checks parent source text
and trusts those objects. The qualification reused the freshly
checked aggregate tree.

```sh
work=$(mktemp -d)
bash formal/lean/audit/S1/counter.sh "$@" \
  --jobs 2 --work "$work/replay"
```

The graph shape, supported scalar control and contract syntax bound
this result. It is a theorem about two linked S1 projections. The
scalar projection retains the live counters and array, eliding
temporary storage after validating the corresponding Core instructions.
General Core typing, arbitrary mixed control and equivalence to the
production interpreter remain open.
