#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    for package in frame_distance frame_obligations; do
        mkdir "$work/$package"
        cp -R "$here/../$package/Kamotsu.toml" "$here/../$package/src" "$work/$package/"
    done
    "${KAMOTSU:-kamotsu}" --package "$work/frame_obligations" build >&2
    bin=$work/frame_obligations/target/debug/frame_obligations
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1 && test ! -s partial && test -s error || {
        echo "expected refusal for $*" >&2
        exit 1
    }
}
# Three exact source files retained from the independent frame proof host.
audit=$here/../core_axioms.lean.inc
while read -r i mode import expected; do
    printf '{"module":"BitsCase%s","theorem":"entry%s"}\n' "$i" "$i" > names
    {
        if [ "$i" = 2 ]; then echo '-- Norito.SliceDistance.word_distance'; fi
        printf 'theorem entry%s (a b : BitVec 8) : (a &&& b) + (a ||| b) = a + b := by bv_decide (config := {binaryProofs := false, trimProofs := false})\n' "$i"
    } > body
    "$bin" "$mode" names body "$audit" > packet
    test "$(head -1 packet)" = "$import"
    test "$(tail -n +2 packet | shasum -a 256 | cut -d' ' -f1)" = "$expected"
done <<'CASES'
0 theorem plain ff651f83191081c99398207b975005e272cb9e4ab239c12d2ac1488c39180b9a
1 scoped plain 3edd7a4d6c482dfcc07e37ad70a20e2c1e124e6b2a25fae69e8914a896cdac16
2 theorem distance 68affe5c9f927335df5bca261e666745bea18d4ee9d29394ab246d5ea7e795ee
CASES
for data in '.module="../escape"' '.theorem="empty..part"' '.theorem="claim\nextra"' '.module=""'; do
    jq "$data" names > changed
    refuse scoped changed body "$audit"
done
echo '[3406364938,3943170347,2592768362,3942711647,1409287970]' > words
"$bin" branch words | jq -e '.inputs==[8,9,1] and .discard==[10,11] and .delta==61 and .count==5 and
    .terms==[[3,"!=",0],[1,"<=",2],[2,"-",1],[3,"<=",7],[3,"<=",4]] and .premises==[5,6,8,9]' >/dev/null
jq '[3943170367,1409286144]+.' words > guarded
"$bin" guarded guarded | jq -e '.count==7 and .delta==63' >/dev/null
jq '.[6]=1426062946' guarded > backward
"$bin" guarded backward | jq -e '.delta == -7' >/dev/null
refuse guarded words
refuse branch guarded
for i in 0 1 2 3 4 5 6; do
    jq --argjson i "$i" '.[$i]+=1' guarded > bad
    refuse guarded bad
done
jq '.[0]+=65536' guarded > bad
refuse guarded bad
grep -q 'wrong pointers' error
echo 'Checked three Lean sources, forward and backward branches and 14 refusal cases.'
