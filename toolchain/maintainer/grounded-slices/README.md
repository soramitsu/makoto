# Replaying sliced library-kit witnesses

Run this check from the repository root.

```sh
sh toolchain/grounded-slices-test.sh target/toolchain/makoto-seed
```

The four statement and certificate pairs come from the library-kit release
with Ofuda SHA-256
`7bff93c781869f66eca31b54a5b470973e00221bfc482deaf27f959a17cf3cc5`.
The statement archive has SHA-256
`c1e3fcb69c5ebb9ef07a2acfc7233ea585a88e28725a38ae798ad57bc4eef23b`.
Preserve the bytes without a trailing line feed.

The independent source observer used selector `sliced` on the original
goals. The test pins its matrices in the signed format emitted by
`branches::matrices`, including all zero cells.

| Fixture | Reason for inclusion |
| --- | --- |
| number | 47 branches, 2,174 rows and 25 columns |
| choice | 4 branches, 168 rows and 41 columns |
| order | The integer depth cannot exceed 128. Each strict direction of a disequality contradicts the signed offsets. |
| long | The whole goal and the retained component both exceed 65,535 bytes. |

Levels 19 and 20 decode these four envelopes without awarding proof
credit. Level 21 regenerates a strictly smaller component first. The
ordered rule checks a singleton contradiction. Otherwise, the grounded
rule checks every branch of the regenerated graph. Doubling all weights
preserves each proof. The test rejects zeroing any one branch, malformed
shapes and changed claims. Run the full release gate separately to check
source regeneration and the outer evidence bindings.
