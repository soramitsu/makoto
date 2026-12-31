#!/bin/sh
# Check all source edits without building eleven separate compilers.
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

# Each control with its family, seed budget and source file.
cat >"$tmp/controls" <<'CONTROLS'
stale-check data 4000 toolchain/validate/val_flow.mkt
strict-quotient arithmetic 400 toolchain/nativeproof/np_division.mkt
remainder-sign arithmetic 800 toolchain/nativeproof/np_truncation.mkt
signed-full-mask arithmetic 2000 toolchain/nativeproof/np_masks.mkt
or-of-bounds arithmetic 2000 toolchain/nativeproof/np_ranges.mkt
read-after-update collections 800 toolchain/nativeproof/np_ranges.mkt
spread-write collections 400 toolchain/nativeproof/np_reads.mkt
dropped-offset collections 400 toolchain/nativeproof/np_reads.mkt
narrow-group compiled 400 toolchain/cgen/cg_group.mkt
swapped-count compiled 400 toolchain/cgen/cg_group.mkt
unsigned-shift compiled 400 toolchain/cgen/cg_int.mkt
CONTROLS
cat >"$tmp/sites" <<'SITES'
// stale-check
gone = may_contain(&p,q,at) && !(keep && at.n == q.n);
// strict-quotient
let low = ob_term::le(product,n,&mut t);
// remainder-sign
let third = imp(u,v,&mut t);
// signed-full-mask
if !is_low_mask(n) || (sign == BTRUE && n >= modulus/2) { return 0; }
// or-of-bounds
let hi = most(x.hi,y.hi);
// read-after-update
return hull(before,v);
// spread-write
let same = relation(&p,EQ,at,i,&mut t);
    let inside = in_bounds(&p,base,at,&mut t);
// dropped-offset
let at = infix(ADD,start,i,&mut t);
// narrow-group
let bits = num(&mut u.t,cg_types::bits(plan.input)*2);
// swapped-count
let a = if c.element_first { value } else { needle };
    let b = if c.element_first { needle } else { value };
// unsigned-shift
return faulty(f4(&mut t,b"mk_i_shr(#, #, #, #)",lhs,rhs,width,flag),SHIFT,fails);
SITES
cat >"$tmp/edits" <<'EDITS'
// stale-check
gone = is_prefix(&p,q,at) && !(keep && at.n == q.n);
// strict-quotient
let low = ob_term::lt(product,n,&mut t);
// remainder-sign
let third = v;
// signed-full-mask
if !is_low_mask(n) { return 0; }
// or-of-bounds
let hi = least(x.hi,y.hi);
// read-after-update
return v;
// spread-write
let same = relation(&p,LE,at,i,&mut t);
    let inside = in_bounds(&p,base,at,&mut t);
// dropped-offset
let at = i;
// narrow-group
let bits = num(&mut u.t,cg_types::bits(plan.input));
// swapped-count
let a = if c.element_first { needle } else { value };
    let b = if c.element_first { value } else { needle };
// unsigned-shift
return faulty(f3(&mut t,b"mk_i_shr(#, #, #, 0)",lhs,rhs,width),SHIFT,fails);
EDITS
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
# The order, the partial last batches and the changed bytes, by another program.
cut -d' ' -f1 "$tmp/controls" | cmp - "$tmp/names"
while read -r name family seeds file; do
    echo "$name"
    awk -v file="$file" -v family="$family" -v seeds="$seeds" 'BEGIN {
        print file, family, seeds
        for (n = 0; n < seeds; n += 163) print n, (n+163 < seeds ? n+163 : seeds), n+163
    }'
    # The edited section in the place of the original one.
    awk -v name="$name" '/^\/\/ / { mine = $2 == name } NR == FNR { if (mine) edit = edit $0 "\n"; next }
        mine { if (/^\/\/ /) printf "%s", edit; next } { print }' "$tmp/edits" "$tmp/sites"
done <"$tmp/controls" | cmp - "$tmp/results"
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
