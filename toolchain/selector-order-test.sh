#!/bin/sh
# Generate raw statements from public, synthetic names. The producer
# receives only their source inventory. No archive or old rows are read.
set -eu
if [ "$#" != 1 ]; then
    echo "usage: $0 PRODUCER" >&2
    exit 2
fi
producer=$1
export PATH=/usr/bin:/bin LC_ALL=C
ulimit -s "$(ulimit -Hs)"
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-order.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
base=sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000' > "$work/claims"

fact() {
    printf '  (h%s : %s) →\n' "$h" "$1"
    h=$((h+1))
}

context() {
    printf 'sample::%s#s1.%s.1\000' "$1" "$2"
    printf '∀ (x0 : Int) (x1 : Int) (x2 : Int) (t0 : Bool) (x0_s : List Int),\n'
    h=1
    fact '(t0 = true) ∨ (t0 = false)'
    while [ "$h" -le "$3" ]; do fact "x2 ≤ ($h : Int)"; done
    fact '(0 : Int) ≤ x0'
    fact 'x0 ≤ (18446744073709551615 : Int)'
    fact '(0 : Int) ≤ x1'
    fact 'x1 ≤ (18446744073709551615 : Int)'
}

# A plain index already has an interval proof in this medium context.
index_claim() {
    context index bounds 97
    fact 'x0 ≤ (7 : Int)'
    fact '((Makoto.Seq.len x0_s) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (18446744073709551615 : Int)))))'
    printf '  x0 < (Makoto.Seq.len x0_s)\000'
}

# The live guard implies x0 > x1 >= 0. The tautologies consume initial
# selection slots but vanish on simplification. Preserve earlier matrix
# proofs before trying the concrete-encoding control projection.
subtract_claim() {
    context "$1" overflow 129
    fact 't0 = (decide (x0 ≤ x1))'
    fact "t0 = $3"
    fact 'x2 ≤ x0'
    i=0
    while [ "$i" -lt "$2" ]; do fact 'x0 = x0'; i=$((i+1)); done
    fact '(x0 * (2 : Int)) ≤ (18446744073709551615 : Int)'
    printf '  ((0 : Int) ≤ (x0 - (1 : Int))) ∧ ((x0 - (1 : Int)) ≤ (18446744073709551615 : Int))\000'
}
{
    index_claim
    subtract_claim first 32 false
    subtract_claim second 33 false
    subtract_claim third 34 false
} >> "$work/claims"
"$producer" produce "$base" "$work/claims" > "$work/rows"
sed -n 's/^.*"id":"\([^"]*\)".*"translation":"\([^"]*\)".*/\1 \2/p' "$work/rows" > "$work/routes"
cmp "$work/routes" - <<'EOF'
sample::index#s1.bounds.1 bounds
sample::first#s1.overflow.1 focused
sample::second#s1.overflow.1 grounded
sample::third#s1.overflow.1 relational
EOF
"$producer" verify "$base" "$work/claims" "$work/rows" > "$work/count"
printf '4\n' | cmp - "$work/count"
refuse() {
    rc=0
    "$producer" "$@" > "$work/out" 2> "$work/error" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
}
sed '4s/"weights":.*/"weights":[[0],[0]]}/' "$work/rows" > "$work/bad"
refuse verify "$base" "$work/claims" "$work/bad"
# With the opposite decision, x0 = x1 = x2 = 0 is a counterexample.
subtract_claim invalid 34 true >> "$work/claims"
refuse produce "$base" "$work/claims"
echo 'Verified four projection priorities and rejected changed rows and a false subtraction.'
