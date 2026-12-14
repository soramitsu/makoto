# Edwards arithmetic comparison

[The adapter](compare.py) checks the SHA-256 pins of the complete Edwards
source, its interface and the upstream comparison files. It copies the six
executable functions and their helpers into a temporary 0.2 binary. The
function bodies are unchanged. Their visibility is private in this binary.
[The driver](driver.mkt) uses the host clock to select the wide slice
domain. It runs under a checked native build with the embedded
`makoto-linear/4` profile.

The original library retains seven tests with nine open assertions. In
the temporary binary each test returns a Boolean, with a failed assertion
returning false. All seven results must pass. These are runtime checks.
The binary's 345 replayed obligations exclude the nine assertions. This
comparison does not qualify a library release or establish constant-time
machine code.

## Running the comparison

Use Python 3.11 or later on the native compiler's host. Point `PACKAGE`
at the complete candidate directory containing `src/edwards.mkt` and
`conformance/`. Point `KAMOTSU` at the frozen compiler. From this directory
run the following to use only Python and the local Makoto toolchain.

```sh
python3 -B compare.py --kamotsu "$KAMOTSU" --package "$PACKAGE"
```

For a separate comparison with Rust Dalek 5.0.0, use the same package's
locked Rust project with its dependencies cached. The recorded run used
Rust 1.99.1. Keep the Cargo target outside the package.

```sh
set -eu
out=$(mktemp -d)
CARGO_BUILD_JOBS=2 cargo build --release --locked --offline \
  --manifest-path "$PACKAGE/conformance/Cargo.toml" --target-dir "$out"
python3 -B compare.py --kamotsu "$KAMOTSU" --package "$PACKAGE" \
  --reference "$out/release/curve-reference"
```

The adapter invokes Makoto with three jobs, an isolated home, no evidence
cache and the system tool path. Lean and elan are unnecessary.

## What is compared

Each run combines 148 upstream vectors, 43 scalar and encoding boundary
rows, and 64 deterministic SHA-512 samples. For all 255 rows Python checks
every output byte of four operations against exact integers, affine
Edwards arithmetic and a Montgomery ladder. Six more results per row cover
normalization of one wide and two narrow field inputs, addition,
subtraction and multiplication of the canonical operands. Field vectors
include full u64 lanes, full u32 lanes, the modulus boundary, a second
carry out of bit 255 and each lane in isolation.

Both modes check the 100 upstream known answers for prime-order key
admission and the verification equation. The Rust run additionally checks
both predicates on **all 255 rows**. The adapter rejects twelve independent
changes to a known-answer row, one per predicate and one high byte in each
of the ten 32-byte outputs.
