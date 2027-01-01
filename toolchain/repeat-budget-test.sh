#!/bin/sh
# Synthesize adjacent closed quantified statements from data sizes alone.
# A statement one item wider than the enumeration budget needs a proof
# for each projected range. No archived certificate is used here.
set -eu
if [ "$#" != 1 ]; then
    echo "usage: $0 PRODUCER" >&2
    exit 2
fi
producer=$1
export PATH=/usr/bin:/bin LC_ALL=C
ulimit -s "$(ulimit -Hs)"
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-repeat.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
base=sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
printf 'import Makoto.Prelude\nimport Makoto.Proof.Termination\n\nnamespace MakotoPkg\nnoncomputable section\n\nend\nend MakotoPkg\n\000' > "$work/claims"
add_range() {
    n=$1
    xs="(List.replicate ($n : Nat) (7 : Int))"
    len="(Makoto.Seq.len $xs)"
    item="(Makoto.Seq.get $xs w0)"
    check="(∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < ($n : Int)) → (((0 : Int) ≤ $item) ∧ ($item ≤ (18446744073709551615 : Int)))))"
    claim="(($len = ($n : Int)) ∧ $check) ∧ ($len = ($2 : Int))"
    printf 'sample::block%s#s1.bounds.1\000%s\000' "$n" "$claim" >> "$work/claims"
}
add_range 4096 4096
add_range 4097 4097
"$producer" produce "$base" "$work/claims" > "$work/rows"
sed -n 's/^.*"translation":"\([^"]*\)","weights":\(.*\)}$/\1 \2/p' "$work/rows" > "$work/summary"
printf 'computed [[1]]\ncomponents [[1],[1],[1],[1]]\n' | cmp - "$work/summary"
"$producer" verify "$base" "$work/claims" "$work/rows" > "$work/count"
printf '2\n' | cmp - "$work/count"
refuse() {
    rc=0
    "$producer" "$@" > "$work/out" 2> "$work/error" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
}
sed '2s/,"bounds"//;2s/,\[1\]//' "$work/rows" > "$work/short"
refuse verify "$base" "$work/claims" "$work/short"
sed '2s/\[1\]/[0]/' "$work/rows" > "$work/bad"
refuse verify "$base" "$work/claims" "$work/bad"
add_range 4098 4099
refuse produce "$base" "$work/claims"
echo "Verified the 4096 and 4097 repeat boundary and rejected missing components, zero rows and a false length."
