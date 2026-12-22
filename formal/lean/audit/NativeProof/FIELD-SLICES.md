# Native receipts for nested list fields

The [Copy fixture](../S1/nested_loan/main.mkt) passes two slices through
record fields. Its helper reads the first byte of one slice and writes it
to the first position of the other. Each access requires a nonempty
slice. The package uses `makoto-linear/4`. The final two prepared
receipts use `makoto-linear/4-field-slice/1` and the direct selector.

## Reproduction

Use an immutable source copy, Rust 1.94.1 with the locked dependencies,
Python 3.12 and Lean 4.30.0 with its matching `leanchecker`. Run from the
repository root on Apple ARM64. Use a fresh Cargo target per checkout.

```sh
set -eu
export RUSTUP_TOOLCHAIN=1.94.1
export CARGO_BUILD_JOBS=2
export MAKOTO_AUDIT_JOBS=2
export CARGO_TARGET_DIR="$(mktemp -d)"
cd formal/lean
lake build --wfail Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination Makoto.Proof.Word
lake env python3.12 -B audit/NativeProof/check_modules.py
cd ../..
audit=formal/lean/audit/NativeProof
python3.12 -B "$audit/field_slice.py" --mutations
python3.12 -B "$audit/field_slice_receipt.py" --output "$CARGO_TARGET_DIR/field-audit"
python3.12 -B "$audit/evidence_read.py" \
  --ofuda "$CARGO_TARGET_DIR/field-audit/locked/target/release/arith.ofuda"
python3.12 -B "$audit/evidence_wire.py" --controls \
  --ofuda "$CARGO_TARGET_DIR/field-audit/locked/target/release/arith.ofuda"
```

The first two Lean commands prepare the standard independent audit
modules. A focused run can reuse matching modules via `--lean-path DIR`.
The receipt audit accepts `--kamotsu FILE` and `--harness FILE` for
immutable compiler and library-test executables from the same source
and build. The default builds both in release mode. With `--package DIR`
it verifies that release and builds a fresh locked copy. Use a new
directory for `--output` to retain both Core observations, generated
Lean witnesses and release evidence. Without that option the driver uses
temporary storage.

## What the evidence proves

1. [The matcher audit](field_slice.py) compares the production Rust
   tokens and reconstructs the strengthened formula from its constructors.
   Each selected path has 1 to 32 named fields. The root and both integer
   endpoints each have one binder declaration. Each field name resolves
   uniquely in the datatype table and the result must be a list of
   integers. A matching length must occur in an outer hypothesis or under
   positive conjunctions. The selector spends one visit per node with a
   limit of 262,144. The audit exercises 24 changes to the matcher.
2. [The field theorem](FieldSlice.lean) proves that successful search
   finds a nonnegative literal equal to the length of the requested
   list. It proves the slice width and strict positivity for any list
   whenever `0 ≤ lo ∧ lo < hi ∧ hi ≤ n` and `len xs = n`. Omitting
   any comparison or taking the length of another field admits an
   empty slice.
3. [The row proof](FieldSliceBounds.lean) interprets the observed
   hypotheses in their original order. H1 supplies the left or right
   length through its respective nested conjunction. The quantified
   byte conditions and flag bounds are unused. The direct translation
   includes H2–H6, H8–H9 and H11–H15. Lean proves nonnegativity of all
   twenty common rows on the five scalar columns for every input
   satisfying the premises. H3 or H12 supplies the lower bound. Failing
   strictness or the upper bound supplies the last row of one of the
   two branches. This last argument works independently of the endpoint
   equations and of the length literal.
4. [The receipt proof](FieldSliceReceipt.lean) uses the typed reader,
   profile selector, canonical encoder, signed row packing and
   [the checker execution theorem](MixedReceipt.lean). The
   [driver](field_slice_receipt.py) checks the exact pinned Copy
   inventory before using its statements. It compares the prepared
   claim, all sixteen hypotheses, binders, retained premise positions,
   signed matrices and host calls with the compiler's own replay
   trace. The generated Lean modules check equality with every signed
   row and replay the canonical witness bytes using the actual
   digest-pinned checker Core. They prove each original proposition
   for every `Pair` and every assignment of the endpoint temporaries
   satisfying its original hypotheses.

The test observer labels its historical `expected.profile` field with
the constant `makoto-linear/3`. The package profile comes from the
verified Ofuda and the prepared profile comes from the canonical
certificate. The audit checks both independently. It uses the test
observer's regenerated base, obligation ID, goal digest, translations,
matrix and call data.

## Measured replay

The release compiler had SHA-256
`397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3`.
The matching test harness had SHA-256
`1220c484d8caa4f12ca9ef2a532d71cf099b7448460c4d3e6f7e9f15138c8cbd`.
The original ten goals all replayed, with no assumptions or rejected
candidates. The independent locked rebuild reproduced the package lock,
binary, Ofuda and every evidence file. Verification used an empty tool
path and disabled evidence cache. The release was an unreviewed local
rehearsal at stage S0.

| Obligation in `main::fan#s3` | Field | Endpoint equations | Unit-weight rows, one-based |
| --- | --- | --- | --- |
| `precondition.1` | `p.left.bytes` | H2 and H4 | 1, 5, 21 and 4, 21 |
| `precondition.2` | `p.right.bytes` | H11 and H13 | 13, 17, 21 and 16, 21 |

Both receipts contain 379 canonical bytes. Their domain-tagged evidence
digests are `c5ad70635f7f34524baf39d753251f3484ccc14a137aa724d2b9e1999db0aea2`
and `021b5f990e4df4a20959c938b06fe5a057eddc6da73dca760811a2751efcd8e6`.
Each has two 21-row matrices with six entries per row including the
constant. The proof rejects the other obligation's ID, a trailing byte
and the sibling's branch matrices with the original weights.

The focused Lean check replayed the three field modules and the
generated witnesses with `leanchecker`. The transitive assumption audit
covered 17 field lemmas, the expanded profile selection theorem and 11
conclusions per receipt. It allows only `propext`, `Classical.choice`
and `Quot.sound`.

The independent decoder exercised 917 inputs across 50 selectors and
94 replay mutations. The schema audit checked 577 controls and the
Lean encoder matched 166 Rust-checked encodings. Both typed readers
agreed on 929 controls and accepted all ten Copy receipts. The
independent identity observer matched all ten ordered statements and
receipt objects in the replay base. The original
vector-slice receipt and its 13 matcher mutations also passed.

The scope is the two observed Copy obligations and the general field
selection and list arithmetic lemmas. The production frontend, raw
observation and extraction, field type lookup and source-to-goal
translation remain trusted. The proof does not establish arbitrary
Rust execution, native code generation, or a global assurance stage
change.
