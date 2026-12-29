# Terminal selectors in Arm decoders

The [Makoto reader](length_selectors/README.md) checks every repaired decoder with
more than one static execution call. The [ordered call inventory](execution-sites.md)
has 11,235 sites. Of those, 9,095 are in the 1,769 decoders here.
The other 2,140 decoders with a call each have one site. A site is
identified by its decoder and zero-based position in that decoder.
The reader also checks the corresponding position in the global
inventory, including the target name, argument lists and outer
condition flag.

| Terminal selector | Decoders | Emitted calls |
|---|---:|---:|
| Current VL | 1,709 | 8,545 |
| Current SVL | 6 | 30 |
| Element size, then VL | 19 | 380 |
| Three element sizes under `ConditionPassed` | 4 | 12 |
| Four element sizes under `ConditionPassed` | 16 | 64 |
| Four floating-point sizes | 14 | 56 |
| Element size, then index width | 1 | 8 |
| Total | 1,769 | 9,095 |

## Control-flow checks

[The source and C readers](length_selectors/src/main.mkt) extract both
decision trees and the entry path for each terminal call.

* On the Sail side they read the literal cases, nested matches,
  assertions, execution calls and wildcard behavior. They independently
  reconstruct each call's enclosing tests and earlier misses.
* In C they identify the exact integer temporary and its comparison,
  check the failure label at the end of the case and follow the
  success jump to the enclosing match exit. They compare the full
  sequence of failed comparisons and taken tests. The operand
  copies and their ordering must match the earlier site inventory.
  All 9,095 calls are followed by a pending-exception test and an
  edge to the decoder's exceptional return.
* The normal path follows result copies and forward jumps to the
  final return. This accounts for 10,897 bypassed calls to
  `sail_match_failure` in the enclosing joins. There are 1,791 unit
  defaults in length matches and 58 assertion defaults in the
  retained size and index matches.
* The 75 ordinary constraint assertions inside individual arms are
  recorded at their actual locations in both programs. Applying the
  selector theorem to execution entry assumes a selected arm passed
  its pre-call assertions. The 58 constant-false defaults are a
  distinct set. Lean proves that none is selected.

For 1,728 reads the [feature-bank model](feature-bank.md) supplies
the checked `CurrentVL_read` template. It reads SVL first, queries
`HaveSME` at feature index 233 and inspects `PSTATE.SM` only with
SME present. It takes the non-streaming read unless both tests
succeed. Six decoders read SVL directly. An unsupported length falls
through to unit, including inside a nested size match. The proof
permits arbitrary shared results of the underlying streaming and
non-streaming reads. It assumes normal helper returns, a matching
SME decision and a common one-bit SM value.

The reader reconstructs the multiple assignments to `esize` and
`fltsize` using the [guarded-write model](execution-writes.md).
It checks the final shadow copy and the exact integer consumed in
each case comparison. The 53 size histories have six distinct
normalized programs and no external value replies. The 20 A32
histories share the outer condition decision. A failed condition
returns without an execution call.

The remaining insert decoder has 12 source arms and eight C calls.
Its five-bit scan reads bits 20 through 16. The reader checks the
throw when the lowest set bit lies above position three, including
the no-set-bit result of five. On a continuing path, shifting eight
gives 8, 16, 32 or 64. Bit 14 selects an index width of 64 or 128.
The four arms below sizes 128 and 256 have no C execution calls.
The reader checks the two residual empty labels and verifies there
is no transfer to either. Lean proves that the original six-way
source tree and shortened C tree agree for every permitted size
and both high-bit outcomes.

## Lean theorem and scope

[InnerLengths.lean](InnerLengths.lean) compares a source first-match
search with the emitted forward chain. It checks the order of length
queries, computes the selected size from a common opcode, and models
a pending reply on return from a chosen execution call. For any common
state and pending replies, `Correct` states that both decisions and
their resulting transfers agree, the assertion fallback is avoided,
and a selected local index `i` satisfies both `i < row.count` and
`row.offset + i < 11235`.

[The generator](write_traces/src/main.mkt) emits nine program shapes,
paired decision trees, and the ordered list of certified rows.
`NiuePay.InnerLengths.every` applies `Correct` to every member
of `inventory`. The generated proofs also establish the decoder
count and the sum of call counts.

The result concerns the terminal selector after preceding decoder
work permits it to run. It assumes successful value preparation,
the stated primitive and storage semantics, and a clear incoming
pending flag. Earlier feature or opcode rejection, pre-call assertion
truth, the contents of exception payloads, execution bodies and
state changes inside helpers require their own checks. The Lean
proof covers the normalized programs. The Makoto readers, the shared
Python readers for lexical paths and guarded writes, the sealed input
identities and the bindings from raw syntax remain trusted.

## Evidence and replay

Use `kamotsu` and `makotoc` built from this checkout on PATH. Run
`sh length_selectors/test.sh` here for a standalone two-arm check. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

The CLI reopens the pinned Sail model, repaired C, dispatch and
execution signatures, previous dimension proof and ordered call
inventory. The 15 negative controls change the reader, selector
literal, branch destination, size writer, condition, pending path,
default behavior or pruning. The fresh run builds and checks seven
Lean modules with 103 audited declarations including the parents.
Archive mode re-extracts the programs and checks the pinned contents
and logs without invoking Lean.

Run from this directory with Python 3.12 and Lean 4.30.0. Set `base`
to the directory of qualification archives, `leanbin` to the Lean
binary directory, and `out` to a new output directory.

```sh
ulimit -S -s 65520
packet="$base/qualification-sail-20261221"
arm="$base/qualification-dispatch-20261221/arm64"
root="$base/qualification-retry-20261221"
operands="$base/qualification-operands-20261221"
python3.12 -OBS operand_proofs.py --run-lengths --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --out "$out" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-lengths --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --archive "$out"
```

All indices below start at zero.

* `positions.json` holds decoder and local call pairs. `arms.json`
  adds the global site, the normalized source and C statement
  indices, and the list of positive selector keys and values.
* `paths.json` maps each decoder to its two trees, full test paths,
  resolved producers, program number, inventory index, global offset,
  calls, pending transfers, joins and defaults. Source indices count
  lines after stripping the body. C indices refer to the split
  statements in `paths.prepare`, with the two isolated unused
  labels removed from the insert decoder.
* `assertions.json` records decoder, source assertion ordinal, local
  call, and emitted assertion ordinal for each of the 75 conditional
  constraints. `unreachable.json` records decoder and emitted assertion
  ordinal for each of the 58 unreachable defaults.

The expected SHA-256 of `report.json` is
`698db3ea40e3c5f7032f975ece21859722a5cb9527349e27d78ce7d1de678001`.
