# From decoder choices to operand calls

[InnerJoin.lean](InnerJoin.lean) uses the opcode and condition flags
of the operand machine to run the [terminal selector](inner-lengths.md).
The 2,140 single-call decoders use ordinal zero on the permitted
branch. The 1,769 multi-call decoders use their certified decision
trees. The gate is present in 1,022 decoders and 1,078 sites.

[InnerJoinIndex.lean](InnerJoinIndex.lean) proves by induction that the
global label at `offset + i` gives exactly the originating decoder,
local ordinal, execution target and outer condition flag. The
[generated proof](decoder_join/src/main.mkt) checks contiguity to site 11,235,
all gate flags against `OrderedSites.rows`, and the full list of
multi-call rows against `InnerLengths.inventory`. All indices start
at zero. `headers.json` contains decoder, execution target, offset,
count, gate and selector program. Singletons have a null program.
`labels.json` and `sites.json` preserve repeated sites in order.

* `NiuePay.InnerJoin.every` applies the [ordered operand proof](execution-sites.md)
  at any in-range ordinal. The result may be a skipped call.
* `NiuePay.InnerJoin.invoke` starts with a source choice of that
  ordinal and proves the same C choice. It proves that the gate
  passed, so both evaluations invoke with equal argument lists of
  the program's arity. This covers 11,235 call sites, with 74,418
  explicit source arguments and 31 additional unit values in C.
  The premise `OperandSites.atCall` requires operand availability
  on the entered branch.

## Proving availability

[InnerPlain.lean](InnerPlain.lean) proves `atCall` for base slots,
checked dimensions, traces without reply requests, and unrestricted
scalar shapes apart from the IT and SIMD cases. The trace proof
checks guards, values and bit widths, including both alternatives
of expressions. It uses the actual outer flag for gated writes.
Two evaluations varying IT and SIMD inputs distinguish the two
exceptional scalar shapes. The proof uses different observations
only to establish inequality with those shapes. Agreement of
samples never serves as evidence of universal equality.

[The classifier](site_tables/README.md) produces `verdicts.json` in
`OperandCorpus.programs` order. Each pair gives the result with
and without an outer condition, in `false` then `true` flag order.
Lean checks the complete mapped list by reduction. Of 4,817 programs,
4,401 qualify under either flag and another 122 under the gated
flag. Looking up the actual flags and programs covers **10,495**
of the 11,235 sites. `NiuePay.InnerPlain.available` derives
`atCall` from the static verdict and gives the same conclusion as
`invoke`. `available.json` stores decoder, local ordinal, global
ordinal and program. `remaining.json` adds the required checks for
each of the 740 outstanding sites, with overlapping categories.

| Required check | Sites |
|---|---:|
| Normal helper result | 340 |
| Defined write replies | 339 |
| `immh` | 33 |
| IT architecture | 24 |
| `imm5` | 12 |
| SIMD expansion | 5 |
| `imm3H` | 2 |

These conclusions concern the projected operand machine. They
assume the earlier decoder events permit the terminal choice and
use the primitive, storage and state interpretations of the parent
proofs. The readers bind raw programs and indices outside Lean.
The claims stop at the arguments of the execution call.

## Reproduction

Use `kamotsu` and `makotoc` built from this checkout on PATH. See the
[decoder regression commands](README.md#decoder-and-operand-regressions) for generated inputs.

From this directory, use Python 3.12 and Lean 4.30.0. Set `base`
to the qualification archive directory, `lengths` to the verified
selector output, `leanbin` to the Lean binary directory, and `join`
and `plain` to two new output paths.

```sh
ulimit -S -s 65520
packet="$base/qualification-sail-20261221"
arm="$base/qualification-dispatch-20261221/arm64"
root="$base/qualification-retry-20261221"
operands="$base/qualification-operands-20261221"
python3.12 -OBS operand_proofs.py --run-join --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --lengths "$lengths" \
  --out "$join" --lean-bin "$leanbin"
python3.12 -OBS operand_proofs.py --run-plain --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --join "$join" \
  --out "$plain" --lean-bin "$leanbin"
```

For archive verification replace `--out "$join" --lean-bin "$leanbin"`
with `--archive "$join"`, and likewise for `plain`. The join reader
reconstructs the ABI, ordered sites and selector tables. It rejects
12 mutations of labels, gates, intervals and arm mappings. The
availability reader uses pinned source and C identities, the join
packet and earlier trace, closure and scalar tables. Fresh runs
check all Lean modules with `leanchecker` and reject four false
Lean statements per packet. Archive runs validate the stored
proof logs and compare all payloads without invoking Lean.

| Packet | Modules | Audited declarations | SHA-256 of `report.json` |
|---|---:|---:|---|
| Join | 33 | 312 | `92ea1e99f4dc9ddd657024d4bc221f4b784040cad203dfd4c370177c188bb021` |
| Availability | 35 | 321 | `3c34df7d91693938090bf9c30a50bebcbf5acb14a6fdd6ea89da574163080a8a` |
