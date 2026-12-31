# Generating native ring identities

[ring.mkt](ring.mkt) is an untrusted writer for the dependent kernel.
It emits ordinary proof terms over the explicit `sqRing` hypotheses.
The verifier does not run the writer. It checks the supplied proofs of
coefficient arithmetic, congruence, distributivity, and all the steps
between the original expressions. There is no additional kernel rule.

Each non-comment line names an equation. Both sides use prefix syntax
with binary `+`, `-`, `*` and unary `~`. Variables are single lowercase
ASCII letters. Binders follow alphabetical order. A natural literal is
the corresponding repeated sum of one, with 0 and 1 printed directly
as the identities. For example,

    Example * + x 1 - x 1 = - * x x 1

The writer orders variable factors, combines coefficients of like terms
and removes pairs of opposite sign. It gives separate derivations from
each side to their common sum of monomials. A failed normalization does
not settle the equality. Resource limits include 4096 input bytes per
equation and 65535 for intermediate coefficient magnitudes.

From the repository root with the self-hosted Makoto seed available,
regenerate and compare the native certificates as follows.

```sh
set -eu
d=$(mktemp -d)
src=examples/learn-reciprocity/native
target/toolchain/makoto-seed < toolchain/reciprocity/ring.mkt > "$d/ring.c"
cc -O1 -std=c11 -fwrapv -fno-strict-aliasing "$d/ring.c" -o "$d/ring"
cc -O1 -std=c11 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$d/ring.c" -o "$d/test"
"$d/test"
for f in "$src"/*.ring; do
    name=$(basename "$f" .ring)
    proof=$src/$name.proof
    if [ -f "$src/${name}identities.proof" ]; then proof=$src/${name}identities.proof; fi
    "$d/ring" < "$f" > "$d/$name.proof"
    cmp "$d/$name.proof" "$proof"
done
if echo 'Bad * x y = * x x' | "$d/ring" > "$d/false"; then exit 1; fi
if echo 'Bad * x = y' | "$d/ring" > "$d/malformed"; then exit 1; fi
```

Use the output only after a successful exit. The writer can stream
earlier theorems before a later equation fails. Inputs and checked
terms live together in [native](../../examples/learn-reciprocity/native).
[extension.proof](../../examples/learn-reciprocity/native/extension.proof)
supplies addition and multiplication of natural casts.
[ring.proof](../../examples/learn-reciprocity/native/ring.proof) supplies
the lemmas for signs, differences of coefficients and variables.
