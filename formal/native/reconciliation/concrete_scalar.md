# Scalar execution on the repaired ARM64 model

[The scalar check](scalar_selection/README.md) covers 127 of the 2,090 bodies
marked `projection only` in the [integrated inventory](integrated.md).
They have 266 incoming call sites and 1,103 generated C argument
positions. The check selects 88 AArch32 bodies with ordinary User-bank
register writes and 39 AArch64 integer bodies. These include packed
arithmetic, saturation, multiplication, division, bitfields, shifts,
permutations, conditionals and flag updates. The selection starts from
the previous target list, so it excludes families qualified separately.

## Reproduce

Use Kamotsu built from this checkout. The [Makoto renderer](scalar_rows/README.md)
translates the jointly checked programs into Lean. The
[trial reader](scalar_samples/README.md) generates each request and the C
observer, then compares post-states. The [independent Makoto
interpreter](scalar_eval/README.md) executes the projected programs on
the same requests. Run these fixtures without an archive.

```sh
sh formal/native/reconciliation/scalar_selection/test.sh
sh formal/native/reconciliation/scalar_rows/test.sh
sh formal/native/reconciliation/scalar_samples/test.sh
sh formal/native/reconciliation/scalar_eval/test.sh
```

From the repository root with the packets unpacked, run

```sh
d=formal/native/reconciliation
q=target/services-02
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
effects="$q/qualification-effects-20261221"
integrated="$q/qualification-integrated-20261222"
scalar="$q/qualification-concrete-20261222/scalar"
python3.12 -OBS "$d/integrated_proof.py" --run-scalars --packet "$packet" --arm "$arm" \
  --effects "$effects" --integrated "$integrated" --archive "$scalar"
```

Offline replay regenerates the two normalized projections from pinned
Sail and generated C, the helper tables, all test inputs, the Makoto
reference outputs, the C driver and Lean sources. It compares the saved
outputs and every archived file and checks the saved Lean dependency
reports against the pinned report. It uses the archived logs for native
and Lean execution.

For fresh checking, set `leanbin` to the Lean 4.30.0 directory containing
`lean` and `leanchecker`. Use the [policy build](constraint_guards/README.md)
on Apple silicon with GMP installed. Run

```sh
work=$(mktemp -d)
python3.12 -OBS "$d/integrated_proof.py" --run-scalars --packet "$packet" --arm "$arm" \
  --effects "$effects" --integrated "$integrated" \
  --build "$q/armv9-policy-20261222" --gmp /opt/homebrew/opt/gmp \
  --lean-bin "$leanbin" --out "$work/scalar"
```

The SHA-256 digest of `report.json` is
`a19dd9db742e93d4fa4166ccb535b63b338e252331cc8fef88dc5fbdbca49d48`.
The fresh check replays seven Lean modules, checks 17 declarations for
axiom dependencies and requires ten false propositions to fail. Both
modes reject two changed Sail helpers, two changed C helpers and five
changed post-state fields.

## Proof boundary

* `targets.json` maps generated function names to the inventory row,
  the input ordinal, argument types, body digests and dynamic event
  counts. `programs.json` contains the normalized commands. The reader
  checks scope and compares each Sail and C result with the prior
  [execution values](effect_scope/src/main.mkt). The 127 bodies contain 831
  helper calls and assertions plus 68 conditionals. The generated Lean
  table preserves order, updates, nested loops and branch choices.
* [Width agreement](ConcreteScalarWords.lean) compares 13 sized bit
  vector operations with integer residues and shifts for all inputs.
  [Bank agreement](ConcreteScalarBank.lean) proves that writes commute
  with converting typed registers to natural numbers. It also proves
  preservation of high halves on A32 writes and discarding writes to
  the A64 zero register.
* [Machine simulation](ConcreteScalarMachine.lean) proves that executing
  a command then converting the whole state agrees with converting
  first and executing the integer model. The proof includes step order,
  register aliasing, assertion failures and loop-carried values. The
  [input and observation theorem](ConcreteScalarFrame.lean) specializes
  this result to the encoded frame. The generated `projected` theorem
  quantifies over every table index and input frame.
* [Physical bank extraction](reply_tables/README.md#scalar-registers-and-saturation) follows 312
  routes through the helper bodies. The 120 A32 cases cover the 15
  registers, reads and writes, both security answers and both answers
  to `HaveAArch64`. The 192 A64 cases cover all 32 indices and four
  read widths or two write widths. Symbolic bit identities check both
  selected registers and preserved or extended lanes. The User mode
  checks take `BadMode` false and the allowed zero-upper choice false.
* [Helper extraction](reply_tables/README.md#scalar-registers-and-saturation) checks the two
  threshold comparisons, each result bit and each reported saturation
  flag for 176 width combinations with three paths each. It reads back
  the 32-bit addition tree and its NZCV branches. The [helper proofs](ConcreteScalarHelpers.lean)
  establish clipping versus ordered branches, zero-width unsigned
  saturation, and the equivalence of unsigned comparison and carry
  threshold for a nonnegative total. Addition uses the low result
  bits, signed overflow, sign and zero tests.

## Executable comparison and limits

The [observer](scalar_samples/driver.c.in) links the unchanged policy object
and repaired runtime. It directly invokes each target 192 times. The
24,384 cases cover boundary values, register aliasing, randomly
distributed words from fixed seeds and all initial NZCV combinations.
The audit requires the [Makoto interpreter](scalar_eval/src/main.mkt)
and [both executable Lean models](ConcreteScalarRunner.lean) to agree
with every native post-state. Observations include all 31 64-bit register
values, PC, SP_EL0 and N, Z, C, V, Q and GE. The C driver rejects
changes to other PSTATE fields, pending exceptions, taken branches and
a change to the disabled sampling state.

The inputs are direct execution arguments. They include cases outside
the decoder image. The driver initializes A32 User or A64 EL0, with
sampling disabled. It skips fetch, decode and architectural instruction
sequencing. The model uses zero for the initial undefined accumulators
and treats division followed by rounding toward zero as a single
truncating quotient. The universal theorem relates the two *projected*
interpreters. They share the normalized program, helper control flow
and mathematical operations outside the width and register models.
Reader correctness, the remaining helper implementations, other global
state and the C compiler remain outside this theorem. Native agreement
is finite. The evidence leaves full Sail-to-C execution equivalence open.
