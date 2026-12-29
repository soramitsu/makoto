#!/bin/sh
# Check all source edits without building eleven separate Rust compilers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
exe=${1:-}
if [ -z "$exe" ]; then exe=$(sh "$here/build.sh" "$tmp"); fi

reject() {
    expected=$1
    shift
    rc=0
    "$exe" "$@" >"$tmp/out" 2>"$tmp/err" || rc=$?
    test "$rc" = "$expected"
    test ! -s "$tmp/out"
}

cat >"$tmp/sites" <<'SITES'
// stale-check
let hit = |p: &Place| may_contain(q, p) && !(keeps && p.proj.len() == q.proj.len());
// strict-quotient
            le(product.clone(), n.clone()),
// remainder-sign
add(imp(le(int(0), x.clone()), le(int(0), r.clone())));
// signed-full-mask
if (m + 1).count_ones() == 1 && (!sign || m < modulus / 2) =>
// or-of-bounds
a.hi.zip(b.hi).map(|(x, y)| x.max(y))
// read-after-update
old.hull(self.bounds(v, d + 1))
// spread-write
                self.relation(Op::Eq, at.clone(), i.clone()),
                self.in_bounds(base, at),
// dropped-offset
let at = infix(Op::Add, start, i.clone());
// narrow-group
let bits = 2 * plan.input.bits();
// swapped-count
let (lhs, rhs) = if plan.element_first {
// unsigned-shift
Shr => format!("mk_i_shr({lhs}, {rhs}, {width}, {signed})"),
SITES
cat "$tmp/sites" "$tmp/sites" >"$tmp/duplicate"
printf "no sites\n" >"$tmp/missing"
"$exe" names >"$tmp/names"
while IFS= read -r name; do
    {
        printf '%s\n' "$name"
        "$exe" plan "$name" 163
        "$exe" patch "$name" "$tmp/sites"
    } >>"$tmp/results"
    reject 1 patch "$name" "$tmp/duplicate"
    grep -q 'found 2$' "$tmp/err"
    reject 1 patch "$name" "$tmp/missing"
    grep -q 'found 0$' "$tmp/err"
done <"$tmp/names"
# Reference order, partial last batches, and changed bytes from the old driver.
hash=$(shasum -a 256 "$tmp/results")
test "${hash%% *}" = 2987f121d36736a39bd7aad49d42e1ab5071e6ed688fdea4665da9bd61cf82d9
reject 2 plan unknown 100
reject 2 plan spread-write 0
reject 2 names extra
printf '%s\n' '{"findings":[{"kind":"internal E0890"}]}' >"$tmp/report"
reject 3 outcome spread-write 100 "$tmp/report"
test ! -s "$tmp/err"
printf '%s\n' '{"findings":[{"kind":"fault"}]}' >"$tmp/report"
reject 2 outcome spread-write 100 "$tmp/report"
printf '%s\n' '{"findings":[],"findings":[]}' >"$tmp/report"
reject 2 outcome spread-write 100 "$tmp/report"
prefix=$(printf '%0159d' 0)
printf '{"findings":[{"kind":"internal"},{"seed":5,"kind":"fault checked","message":"%s\\u8a08tail"},{"kind":"fault release","seed":6,"message":"later"}]}\n' \
    "$prefix" >"$tmp/report"
"$exe" outcome spread-write 100 "$tmp/report" >"$tmp/out"
printf 'spread-write: found within 100 seeds: seed 5: fault checked: %s計\n' "$prefix" >"$tmp/want"
cmp "$tmp/out" "$tmp/want"
"$exe" miss spread-write >"$tmp/out"
grep -Fxq 'spread-write: NOT found in 400 seeds' "$tmp/out"
echo 'Checked all 11 compiler edits, seed schedules and report controls.'
