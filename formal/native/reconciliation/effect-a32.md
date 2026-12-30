# AArch32 data processing and arithmetic shifts

The [reader](a32_bindings/README.md) and [packet replay](integrated_proof.py) inspect 471 surviving execution
functions from `src/instrs32.sail` in the Armv9.4-A packet. Both the
source and the repaired generated C have 69 direct PSTATE.N writers.
VMRS needs floating-point access, traps and system registers. The
other 68 are included. None overlaps the 64 [SVE count targets](inner-effects.md).

| Operation | Execution functions | Static sites | Argument positions |
| --- | ---: | ---: | ---: |
| AddWithCarry, including subtraction and comparisons | 29 | 70 | 311 |
| Logical, immediate and shift operations | 33 | 63 | 302 |
| MUL, MLA, SMLAL, SMULL, UMLAL and UMULL | 6 | 13 | 62 |
| Total | 68 | 146 | 675 |

The sites use 57 operand programs. All 59 A32 and 87 Thumb sites have
an outer condition and one execution call. The counts above refer to
static sites. Reaching a site still requires its inner decoder path.

## Scope of the theorem

[The symbolic reader](a32_reader/src/main.mkt) checks the Sail and
C instruction streams independently. The shared Sail helper reader
and [C parser](helper_syntax/src/main.mkt) supply the syntax.
The Makoto evaluator follows forward C jumps and both outcomes
of every unresolved test. It substitutes local assignments, records
register and carry reads before writes, and checks register writes,
NZCV order, shift and addition requests, PC transfers, exceptional
exits and return values. It visits 856 source and 4,881 C statements
across these paths. It checks [bounds](a32_reader/src/bounds.mkt) for 308 signed machine-integer
conversions. The source tests `d == 15` in three immediate shifts
whose declared destination is at most 7. The C compiler eliminates
these branches. The comparison uses the finite signature bound to
eliminate them on the source side too.

The same evaluator follows all eight zero,
carry and overflow branches of `AddWithCarry` and compares the value
and four flag positions with a separately constructed arithmetic tree.
For each of the five shift kinds and every byte amount, the
[Makoto shift evaluator](reply_tables/README.md) evaluates both bodies with distinct
symbols for the 32 input bits and carry. The 1,025 defined wirings
include zero shifts and register shifts past 32. RRX requires an
amount of one. Both projections reject the other 255 amounts.
Each valid wire row has a presence bit above its 33 six-bit selectors
so a valid all-zero result is distinct from a rejected amount. These
tables describe mathematical shift primitives. The original runtime
has a narrower safe domain as detailed below.

[EffectA32Words.lean](EffectA32Words.lean) proves the bitwise,
slicing, signed conversion, addition, carry, overflow and bit selection
identities. [EffectA32.lean](EffectA32.lean) binds the actual operand
machine outputs by position, checking every integer range, width,
Boolean and shift tag. It computes the event list and applies writes
in order to visible 32-bit register values and NZCV. R15 reads use the
input PC plus 8 or 4 modulo 2^32. PC writes and exception returns are
separate requests. The optional pending bit at an exception-return
request is an input to this projection.

The [generated module](wire_tables/src/main.mkt) `EffectA32Rows.lean` contains
the two independently extracted trees for each target. In namespace
`NiuePay.EffectA32`, `selected_call` proves the decoder label, execution
target, local ordinal, condition and operand program at each ticket's
original global index. Given `OperandSites.atCall` for that program,
it proves equality of the two handlers. `completed` requires a true
condition and a successful result. It gives the common operand list,
its arity, the event validity checks and the resulting frame. An
inactive condition skips the call. A slot mismatch, shift outside
the table or ordinary register write to R15 stays outside the result.

[EffectA32Runtime.lean](EffectA32Runtime.lean) separates request
agreement from User-mode returns. `user_call` and `user_return` in the
generated module apply the same User-mode interpretation to both
sides. `user_return` additionally rules out an exception-return
request on every accepted path and rules out the affected ASR requests
when the original runtime is selected. The visible PC projection
assumes the generated false choice for A32FORCEALIGNPC. Thumb branches
clear the low bit. A32 exchanges to Thumb on an odd address.

The executable readers, correspondence of their normalized operations
to the raw language semantics, primitive and GMP contracts, ABI,
register banking, PC helpers and choices for undefined values remain
assumptions. The boundary checks pin helper bodies and inspect the
constraint and alignment choices. Full state transitions through
those helpers, backing-register upper bits, inner path reachability,
compiler correctness and whole-model Sail/C equivalence remain open.
The theorem is conditional on the operand machine's normality and
availability conditions. A shared failure is never a successful
native effect.

## Runtime findings and native checks

The pinned Sail 0.19 `arith_shiftr` uses the original amount as the
count of sign-fill iterations. With a negative 32-bit word and amount
above 32, its first destination bit index lies outside the word.
The baseline run isolates one such trial in a child, disables core
dumps and checks the observed SIGFPE. It excludes the other 7,360
affected trials. The [separate repair](a32_runtime/src/main.mkt) caps the
amount at the width before the logical shift and fill, and writes
`width - remaining` for positive remaining counts. `fill_index`,
`filled` and `clamped` prove the destination range, coverage and the
resulting arithmetic-shift bit at any position within a word. The
argument assumes a nonnegative amount represented exactly by the
runtime conversion. This family uses 0 through 255.

`arith-shiftr.patch` is generated against the pinned `lib/sail.c`
and applied only to the disposable second link. Its resulting file
SHA-256 is `6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f`.
The Arm object, original runtime and prior evidence stay unchanged.
The separate `shift_bits_right_arith` primitive takes a bit-vector
amount and lies outside this family.

For EL0 User-mode `d == 15` with `setflags` enabled, the pinned
constraint stub selects `Constraint_NONE`. `ALUExceptionReturn` allows
only UNDEF or NOP at that point. The 28 handlers with that arm each
produce the expected assertion diagnostic from
`src/v8_base.sail:42344.58-42344.59` in an isolated child. This branch
remains blocked on both links.

| Linked observation | Original runtime | Clamped runtime |
| --- | ---: | ---: |
| Register or flag returns | 70,319 | 77,680 |
| PC writes | 448 | 448 |
| Blocked constraint controls | 28 | 28 |
| Isolated ASR regression | 1 | 0 |
| Other excluded ASR inputs | 7,360 | 0 |

[The trials](a32_trials/src/main.mkt) call each execution symbol directly
from an initialized EL0 User-mode state. They compare all 15 visible
registers, PC, NZCV and Thumb state and check sentinels in the other
registers and unchanged PSTATE fields. The MOV tests include eight
boundary words and both carry inputs at every defined immediate shift
and every byte register shift for LSL, LSR, ASR and ROR. They exercise
the execution function inputs independently of instruction encoding.
The [word operations](a32_trials/src/words.mkt) use arbitrary-precision
signed sums, shifts and masks independently of the symbolic shift table.
The native driver compiles the projected source once per target, writes
requests separately from the expected register images and reports the
first mismatched byte with the original target, input index and route.

### Fixture check

Run `sh a32_reader/test.sh` from this directory with Kamotsu from this
checkout and `jq` on the path. It compares 16 synthetic paired traces
and all eight addition leaves with digests from the original symbolic
reader. The 25 negative controls cover malformed signatures, changed
flags, narrowing, mask widths, return paths and arithmetic tests.
Run `sh helper_syntax/test.sh` to exercise the shared C grammar.

For the migration comparison, the [pinned new sources](sail-preflight.md)
and the [historical C snapshot](grouped-arm64.md#sail-execution)
were also read directly. Both readers produced identical traces for
all 68 selected definitions and rejected all 357 controls with the
pinned Sail 0.19 library. That C snapshot was generated with 0.17.1.
Replaying the complete theorem and linked trials below requires the
separate regenerated model, object and execution-site evidence.

For the runtime check, set `MAKOTO_SAIL019` to the
[pinned source release](sail-preflight.md#local-replay) and run
`sh a32_runtime/test.sh`. The check reads `lib/sail.c` from that
archive and verifies both source hashes, the exact 599-byte unified
patch and six negative controls. It does not run the downloaded code.
The [link driver](terminal_boot.py) stages the authenticated files
when the object is supplied for a full run.

Run `sh helper_syntax/test.sh` and `sh reply_tables/test.sh` to check
the Sail and C helper trees, wrapper results, carry bits and RRX assertions.
The [A32 reader](a32_reader/src/main.mkt) extracts the shift and addition
definitions from the two source files and the prelude. Use
`sh a32_reader/test.sh` for its declaration and expression checks.

With Kamotsu from this checkout, run `sh a32_trials/test.sh` from this
directory. Six synthetic projections exercise both runtime variants and
all five shift kinds. The recorded fixture digests cover each request,
expected reply and byte offset. This focused test does not require the
Arm object. The linked trial counts above refer to the full packet run.

## Reproduction

Run `sh formal/native/reconciliation/a32_bindings/test.sh` from the
repository root for a portable selection, transfer and boundary check.
The [port comparison](a32_bindings/README.md#port-verification) reproduced
both native streams using a reconstructed model and replayed the eight
`EffectA32Words` declarations. The matching generated join and site
modules are required for the remaining 334 declarations.

Set `object` to the repaired `armv9.o` with SHA-256
`4d9c8abf10047b6a29c4700923148894e3dee86cac7553cfd4782e8a5d600e23`,
`leanbin` to the Lean 4.30.0 binary directory, and `out` to a new
directory. Fresh replay uses the qualified Darwin arm64 toolchain.

```sh
ulimit -S -s 65520
d=formal/native/reconciliation
e=target/services-02
packet="$e/qualification-sail-20261221"
arm="$e/qualification-dispatch-20261221/arm64"
root="$e/qualification-retry-20261221"
operands="$e/qualification-operands-20261221"
inner="$e/qualification-inner-20261221"
python3.12 -OBS "$d/integrated_proof.py" --run-a32 --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --inner "$inner" \
  --lean-bin "$leanbin" --object "$object" --gmp /opt/homebrew/opt/gmp --out "$out"
python3.12 -OBS "$d/integrated_proof.py" --run-a32 --packet "$packet" --arm "$arm" \
  --root "$root" --operands "$operands" --inner "$inner" --archive "$out"
```

Fresh replay runs Lean and leanchecker on 37 modules and audits 342
declarations. Both modes run 357 negative controls. Archive mode
regenerates the body projections, shift table, arithmetic recipe,
runtime patch, native expectations and proof sources. It authenticates
saved observations, proof logs and executable identities against the
pinned report without launching Lean, clang or the model.

`targets.json` holds the 68 execution symbols. Each `calls.json` record
contains the global ordinal, decoder name, local ordinal, target,
program number, original operand row and the source and C argument
positions with their binding kinds. `rows.json` contains the paired
trees and formal bounds. `baseline.bin` and `clamped.bin` encode
each successful observation as 21 little-endian 64-bit values in
the order PC, N, Z, C, V, T and R0 through R14. Isolated controls
emit a single byte, 1 for the constraint assertion or 2 for SIGFPE.
