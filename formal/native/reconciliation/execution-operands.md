# From Arm decoder fields to ordered execution arguments

For the repaired Sail 0.19 emission the local reader follows all 2,976
anonymous argument positions through their producers. It rejects all 896
alternative permutations within each equal-type group. The Lean proof
establishes value preservation for 68,406 of the 74,449 argument positions
in a model of these computations. This covers every position in 8,139 of
11,235 direct calls. The other 3,096 calls require agreement on 6,043
positions. All counts concern the static sites, including inactive paths.

## Reproduction

Run from `formal/native/reconciliation` with Python 3.12 and a Kamotsu
built from this checkout. Set `KAMOTSU` to its path. Set `packet` to
the extracted Sail qualification root containing `inputs/new/arm-v9.4-a`
and `inputs/releases/sail-0.19.tbz`. Set `fixed` to the repaired
`armv9.c`, `LEAN_BIN` to the Lean 4.30.0 bin directory, and `out` to a
fresh directory. For an offline check use the extracted
`execution-operands` directory as `archive`.

```sh
sh operand_sources/test.sh
sh operand_atoms/test.sh
sh operand_replay/test.sh
python3 -OBS operand_proofs.py --run-operands --packet "$packet" --model "$fixed" \
    --out "$out" --lean-bin "$LEAN_BIN"
python3 -OBS operand_proofs.py --run-operands --packet "$packet" --model "$fixed" \
    --archive "$archive"
```

The standalone [producer tests](operand_sources/README.md) compare
Sail and C histories, shadows and dependency trees with the original
reader. The [value tests](operand_atoms/README.md) compare the
classifier, indices and Lean rendering with the original reader. The
[replay tests](operand_replay/README.md) exercise permutations,
origin checks, tree aggregation, source edits and Lean diagnostics.
Set `OPERAND_LEAN_BIN="$LEAN_BIN"` for fresh Lean checks in the value and
replay scripts.

The first packet command builds both modules from source with one worker, runs
`leanchecker`, checks 96 axiom reports and rejects eight false Lean
claims. The second packet command checks archived proof text and pinned logs without
running Lean. Both commands reread the raw sources, recompute the
[execution signatures](execution-formals.md) and decoder bindings, run
the operand controls and reconstruct the six files. The offline check
rejected a copy with an extra byte in `positions.json`.

| SHA-256 pin | Digest |
|---|---|
| Fixed C | `296a03192944291f21b8619ef83c49e3a71a9bd6b17910c5a5c58c46a4d08b76` |
| `report.json` | `a68626925467f17a6690cfd30ba433fe432025e59661072c5578b3cc329638e4` |

## Producer comparison

[The Makoto reader](operand_sources/README.md) reconstructs ordered
Sail assignments and follows C writes before the call. It tracks local
names, compiler shadows, anonymous scratch, casts, copies, literal
widths, arithmetic, tuple projections and alternatives. The comparison
stops at corresponding named inputs. Repeated uses of a named local
share its recorded definition. The ABI reader supplies the ordered
calls, literal checks and SME dimension blocks. Makoto generates
[the alternative C calls](operand_replay/src/orders.mkt), rereads the
actual substitutions and checks [copy identity](operand_replay/src/origins.mkt).
It reconstructs [the producer graphs](operand_replay/src/audit.mkt) from
the parsed histories. The cumulative inventory
contains 61,729 named local positions including 1,175 shadows, 35 direct
decoder parameters, 9,483 integer literals, 195 dimensions, 2,976
anonymous positions and 31 unit dummies.

Anonymous arguments occur at 2,545 sites in 1,189 decoders. At 242 sites
there are 252 groups of anonymous arguments with identical ABI types,
covering 574 positions. The control edits actual C argument lists one
group at a time and re-extracts each changed order.

| Evidence distinguishing positions | Groups | Rejected permutations |
|---|---:|---:|
| Expression or cast source | 218 | 862 |
| Extra copy from `esize` into `datasize` | 10 | 10 |
| Declaration order and later copy order for undefined pairs | 24 | 24 |

The A32 LDRBT A1 example exchanges zero-based positions 2 and 6.
The original sends `m` through `zghz392963` and `shift_n` through
`zghz392962`. Both are copies of distinct scratch values initialized
to zero. The earlier signature reader accepts the exchange. The new
reader also accepts both values, then rejects the changed provenance
with `undefined origin order`. It uses declaration and copy order,
independent of the numbers in temporary names. This detects a change
to this compiler's ordering even when the resulting values coincide.
It leaves the relation between arbitrary Sail undefined choices and
the emitted zeros open.

The [mutation generator](operand_replay/src/edits.mkt) produces 29
further rejected edits, including aliased sources, omitted
initialization, wrong field, width, signedness, arithmetic, literal,
enum, conditional guard and alternatives. One intentional passing edit
replaces the enclosing LDRBT `zConditionPassed` with `zInITBlock`.
The assignment reader does not check this guard. In particular its list
of writes describes textual order and leaves path selection open. Some
operations such as `ediv_int` and `zfdiv_int` share a syntax tag.
A matching tree alone gives no division theorem.

## Value theorem and trust boundary

The [Makoto operand checker](operand_atoms/src/atoms.mkt) checks the supported forms
against the actual selectors, call operands, writers and conversions.
It reads `sail.h`, `sail.c` and the `UInt` and `SInt` mappings in
`prelude.sail`. The exact helper bodies and input hashes are in
`report.json`. The Python readers supply the parse trees, declarations
and ordered writes. Makoto checks the conversions, assembles the
[call indices](operand_atoms/src/inventory.mkt) and renders the
[typed Lean slots](operand_atoms/src/projection.mkt). These translations,
the Sail typecheck and the association of source sites to generated
shapes are trusted here.

[ExecutionOperands.lean](ExecutionOperands.lean) proves that slicing a
common opcode gives the same value as shifting and masking. It models
the sign test, sign-bit complement and subtraction in `sail_signed`,
and proves signed 64-bit conversion succeeds for fields and joins of
at most 32 bits. It proves bounds on the shift count and result for
scales with at most four input bits and base at most 64. It also covers
subfields, increments, tests, a field comparison selecting two literal
alternatives, direct bit arguments and matched constants. The model
uses mathematical GMP operations, 64-bit signed long conversions and
normal, initialized storage. Correctness of the runtime, memory,
compiler and C abstract-machine interpretation remains a premise.

`NiuePay.ExecutionOperands.ordered` proves equality in call order for
every opcode. The target evaluator must return `some` of the source
argument list, including each value's kind. The two incoming functions
for unmodeled values can differ everywhere except at the exact
`.other` positions required by `Agreement`. The theorem `closed`
removes this premise on lists without `.other`. These claims concern
the argument projection at corresponding calls. They require that
both runs reach those calls with the modeled writers active. They do
not establish reachability, callee preconditions, corresponding
exceptions or state changes.

`positions.json` maps decoder names and zero-based call ordinals to
4,651 distinct ordered shapes in `rows`. The generated
`ExecutionRows.lean` checks the `complete` flags in 73 groups and
instantiates `Fixed.all_calls` and `Fixed.complete_call`. There are
3,426 complete shapes. Of 3,909 decoder bodies, 2,039 have all their
call arguments covered. Every remaining decoder has an open position
at each of its calls.

## Remaining value and body obligations

Open positions comprise 2,782 named locals, 1,175 shadows, 1,891
anonymous arguments and 195 SME dimensions. To reproduce the following
breakdown, for every call in `positions.json` visit each `other` index
in its referenced row. Look up that call and index in the execution
signature audit's `sites.json`. For named or shadow locals use the root
of `named.json[decoder][cName][1]`. For anonymous arguments use
`source_tree[0]` from the `anonymous.json` row matching decoder, call
and C slot. Keep each SME dimension label directly.

| Root family | Positions | First proof work |
|---|---:|---|
| Multiple writes | 2,810 | Follow guards, exceptions and the last active writer. Start with SVE `ADD_Z_ZI__` and its optional shift of the immediate. |
| Subtraction, division, shifts, addition, multiplication, modulo | 1,487 | Bind `esize` and concatenated fields in `ASRD_Z_P_ZI__`. Prove positive divisors, signed operation choice and bounds before narrowing. |
| Identifiers, unsigned reads, extension, LSL, joins, zeros, literals, slices, repeats and booleans | 615 | Follow aliases such as `osize = esize` in `ADR_Z_AZ_SD_same_scaled`. Establish dynamic widths before extending the bit-vector theorem. |
| Comparisons, conjunction, disjunction and negation | 564 | Compare two subfields in `CDOT_Z_ZZZ__`, then model short circuiting and state reads. |
| SME dimensions | 195 | For 165 computed and 30 folded cases prove the two divisions and products under each allowed vector length and element size. Start with `ADDHA_ZA_PP_Z_32` and `BFMOPA_ZA32_PP_ZZ__`. |
| Rounding | 144 | Relate FPCR and constructor decoding before proving selection. |
| Immediate, register shift, extend, ASL and carry helpers | 126 | Establish helper calls, result lengths and processor inputs separately. |
| Undefined integers and enums | 102 | Supply a choice relation and validate initialization and copying under that relation. |
| **Total** | **6,043** | |

For each execution routine aggregate the `complete` bits of every
incoming site by `sites.json[decoder].target`. The following counts
measure only whether the argument theorem needs external values.

| Execution definitions | All sites complete | Some complete | None complete |
|---|---:|---:|---:|
| `instrs32.sail` | 176 | 12 | 283 |
| `instrs64.sail` | 80 | 1 | 245 |
| `instrs64_sve.sail` | 1,064 | 0 | 157 |
| `instrs64_sme.sail` | 503 | 0 | 52 |
| **Total** | **1,823** | **13** | **737** |

This audit stops at entry for all 2,573 surviving execution bodies.
The 19 surviving unit routines are a small starting set for effects.
A32 UDF throws `Error_Undefined` and A64 CFINV changes `PSTATE.C`.
Both exercise distinct postconditions without data operands. For
arithmetic bodies, A64 add/subtract with carry has complete arguments
at every incoming site. Stateful register reads, flags and writes
still need proofs. The 15 erased routines and the four pruned calls
remain in the separate [edge audit](decoder_edges/src/audit.mkt).
