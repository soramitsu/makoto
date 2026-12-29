# Historical Saniwa candidates

From the repository root, point `KAMOTSU` at a compiler from this checkout.
Use the original signed source packages and the three archived Ofudas
identified in [the native proof task list](../../../../../docs/native-proof-tasks.md).
The two Lean archives require adjacent evidence directories.

```sh
bash formal/lean/audit/NativeProof/historical_lean_candidates.sh \
  --native "$native_ofuda" --old "$historical_lean_ofuda" --recent "$updated_lean_ofuda" \
  --packages "$packages" --lean-sources "$frozen/formal/lean" --cache "$fresh_cache"
KAMOTSU_EVIDENCE_CACHE="$fresh_cache" "$kamotsu" --package "$packages/norito" build --release --lean-proofs
bash formal/lean/audit/NativeProof/cross_profile.sh --package "$packages/norito" \
  --native "$kamotsu" "$native_ofuda" --reference "$kamotsu" "$packages/norito/target/release/norito.ofuda" \
  --selector-report "$report" --mutations
```

The cache directory must be new, on a filesystem that supports hard links.
The launcher stages it under the requested parent and publishes it only
after every selected object has passed its archive digest and goal identity
checks. Set `HISTORICAL_CANDIDATES` to reuse a frozen native helper. The
archive pins are part of the compiled program.

The 2,744 terms are untrusted proposals. The matching frozen compiler must
check them against the regenerated goals and produce the other three proofs
using their scripts. Run the paired release check before reporting agreement.

## Reduced regression

`bash formal/lean/audit/NativeProof/historical_candidates/test.sh` changes
only the three pins in a temporary source copy. Synthetic archives exercise
unchanged terms, two bound substitutions, both shifted example ranges,
goal renumbering, explicit script selection, four portfolio keys for one
file and the three omissions. The fixture compares 14 cache paths and their
contents to the original implementation, checks link counts and tries 12
altered inputs or destinations. It performs no historical release replay.
