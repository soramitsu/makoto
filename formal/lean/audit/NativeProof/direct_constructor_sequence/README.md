# Direct sequence observations

Run the regression from `formal/lean` with the audit modules built.

```sh
lake env bash audit/NativeProof/direct_constructor_sequence/test.sh
```

For a release, supply the direct closure inventory and the ordered JSON
lines that the observer in `toolchain/nativeproof/observe` prints for the
direct receipts. They must describe the same archive. Without both
arguments the driver checks only the sequence rules of `np_lower.mkt`.

```sh
lake env bash audit/NativeProof/direct_constructor_sequence.sh \
    --inventory "$inventory" --graphs "$graphs" --mutations
```

The Makoto reader pairs source terms with the graph roots and reconstructs
arbitrary-precision affine rows over the projected columns. It checks each
read against the nonnegative facts for its list variables. Comparisons
must have the same nonconstant signed atoms in both directions, allowing
Boolean-only side conditions for Boolean equalities. Roots folded to a
constant are counted separately.

The Lean reader in `direct_constructor_sequence.lean.in` reconstructs
the length and equality results from the raw syntax. Changing the first
expected observation must produce a result mismatch. Separate controls
perturb the intercepts and coefficients before comparing the observed atoms.

## Regression inputs

The two goals in `fixture/inventory.json` and `fixture/graphs.jsonl`
came from the statement and direct receipt observers on a verified
`sequence_probe` release of the following source. The inventory was
checked against the archive and its evidence objects. The expected
`cases.jsonl` preserves the independent original reader's output.

```mkt
fn compare(x: &[u8], y: &[u8])
    requires x == y
{
    assert x.len() == y.len();
}
fn below(x: &[u8], n: usize)
    requires x.len() < n
{
    assert x.len() + 1 <= n;
}
fn main() {}
```

The snapshots exercise the readers. Verification of a release also
requires its actual sources, archived evidence and matching verifier.
