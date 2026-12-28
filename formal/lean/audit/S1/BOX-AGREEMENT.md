# Agreement of live owners and word slots

[BoxAgreement.sound](BoxAgreement.lean) strengthens the
[OpenBoxes result](OPEN-BOXES.md) under an additional structural
check. For every accepted package, every Core projection and every
admitted procedure input, **each completed payload run has a
synchronized owner derivation with matching intermediate words**.
The theorem quantifies over the full checked family. The previous
box checker and release profile are unchanged.

## What agreement means

[Agree](BoxAgreementSlots.lean) says that whenever owner slot `i`
contains a value, that value is a box containing exactly the word in
payload slot `i`. The slot must also belong to the routine's computed
owner mask. A cleared slot imposes no condition on the word bits.
The two representations may therefore treat historical bits differently.

* [The structural pass](BoxAgreementCheck.lean) builds the mask from
  the initial owner positions and all possible move and call-result
  destinations. It checks the entire command and plan pair, including
  both arms, loop heads and bodies. A scalar-only write must be outside
  the mask. A move must agree on both the source and destination.
* [The effects proof](BoxAgreementEffects.lean) handles actual S1
  stores and calls. Dropping an owner or consuming a list of moved
  operands leaves the surviving slots in agreement. The move-list
  proof also identifies the ordered payloads consumed. A boxed call
  result must be installed at exactly the word destination. The proof
  derives the state update from successful preparation, absence of
  exclusive edits and the actual return of the child call.
* [Together](BoxAgreementTrace.lean) strengthens a joint derivation.
  Each primitive update carries the agreement proof for its successor.
  The same word and owner states connect consecutive steps, including
  successive rounds of a loop. Control-only exits preserve both states.
  Projecting the derivation gives the earlier joint run.
* [synchronize](BoxAgreementMatch.lean) constructs this derivation by
  induction on a completed payload run. Induction propagates agreement
  through the first command of a sequence, the selected arm, guards,
  loop rounds, jumps and returns. The proof checks the actual guard
  before using its preparation condition.
* [extension](BoxAgreementVerified.lean) obtains initial agreement
  from the projected entry slots. It proves existence of a completion
  and equivalence between a payload return and the existence of a
  synchronized derivation with those same payload endpoints, return
  value and annotation. Every such completion satisfies the contract
  and drains the frame. The result applies to each reached routine
  under the operational stack relation from an admitted root.

## Boundaries

The checker requires OpenBoxes acceptance **and** the extra pass on
the same Core. There is no claim that every OpenBoxes package passes
the extra check. The proof constructs an agreeing derivation per payload
completion. It does not assert that arbitrary independently chosen owner
walks correspond to a payload execution. The stronger correspondence
is stated for completed runs. The earlier safety theorem still covers
finite cuts.

Each call is one ownership action in its caller. The callee's execution
supplies the returned payload. The separate nested-routine result does
not establish one global heap trace through every call. The proof leaves
physical allocation, deallocation, destructor implementation, field
ownership, mixed loans and boxes, tasks, intrinsics and production Rust
correspondence open. The overall assurance stage remains S0.

## Reproduction

Set `evidence` to the directory containing the OpenLoans, OpenBoxes
and agreement archives. At the repository root run the offline comparison
with Python 3.12 and a Kamotsu built from this checkout for the
[sample and audit drivers](open_cases/README.md).
It verifies the pinned report and regenerates the
source and input inventories without running Lean.

```sh
check_box_agreement() {
  python3.12 -OBS formal/lean/audit/S1/combined.py --stage agreement \
    --bundle target/services-02/qualification-sail-20261221/s1 \
    --parent target/services-02/qualification-inner-20261221/s1 \
    --loans "$evidence/s1" --boxes "$evidence/boxes" "$@"
}
check_box_agreement --archive "$evidence/agreement"
```

For replay put Lean 4.30.0 and `leanchecker` on `PATH` and set
`checked_boxes` to the [checked OpenBoxes tree](OPEN-BOXES.md#reproduction).
Incremental replay trusts 342 parent objects after checking their
regenerated sources. It recompiles and independently checks all eight
new modules. Omit `--checked "$checked_boxes"` to rebuild all 350.

```sh
ulimit -S -s 65520
work=$(mktemp -d)
check_box_agreement --checked "$checked_boxes" --work "$work/checked" --jobs 2
cmp "$work/checked/report.json" "$evidence/agreement/report.json"
```

The first incremental run took 37 seconds with two workers. A second
run in a fresh tree reproduced the report byte for byte. The offline
comparison refused changes to the agreement report, the parent report
and a Cycle receipt. The audit checked 72 theorem declarations against `propext`, `Classical.choice` and
`Quot.sound`. Six transitive dependency scans include 25 required
dependencies and five exclusions for `BoxAgreement.sound`.

The [concrete application](BoxAgreementSample.lean) checks the Split
release and constructs a fully agreeing completion for each triple
of U32 inputs. It returns the first payload when the third input is
positive and the second otherwise. The same file checks two supported
effects and four malformed action pairs, including wrong move sources,
wrong destinations and a scalar overwrite of an owner slot.

[The VM](BoxAgreementVM.lean) checked Split, Cycle and Recursion
against all seven receipts in both file orders and repeated all 46
negative package, sequence and witness checks. These are the same
release bytes and edits as the OpenBoxes VM exercise.

The 38,244-byte report has SHA-256
`8679fa0ddedc741636c543be63d2dd2d084de3d8f0d5a48f332d172ae594966d`.
