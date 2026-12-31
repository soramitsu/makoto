#!/bin/sh
# Regenerate reset observations and bind both choices to all 37 sites.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/overlap_choices
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"

refuse() {
    if "$reader" "$@" > out 2> err; then
        echo "accepted changed input $*" >&2
        exit 1
    fi
    test ! -s out
    grep -q 'invalid overlap' err
}

"$reader" samples > observations
jq -acS . observations > ordered
test "$(shasum -a 256 ordered | cut -d' ' -f1)" = b74003acfd400ba8f7cee2bc2cfb1384814465f9d94416199dc03c02b20640d5
for mode in policy alternate; do
    jq ".$mode" observations > rows
    "$reader" trials rows > stream
    jq -c 'with_entries(.value |= (map(join(" ")+"\n") | add))' rows > want
    cmp want stream
done
jq '.[keys[0]][1] |= .[1:]' rows > short
refuse trials short

before='    case zUnpredictable_LDPOVERLAP: zcbz35791 = zConstraint_UNDEF; break;'
after='    case zUnpredictable_LDPOVERLAP: zcbz35791 = zConstraint_NOP; break;'
printf '{"Unpredictable_LDPOVERLAP":"Constraint_UNDEF"}\n' > rules
printf 'first\n%s\nlast\n' "$before" > input
"$reader" edit rules input > patched
printf '%s\n' '--- a/armv9.c' '+++ b/armv9.c' '@@ -2 +2 @@' "-$before" "+$after" > patch
head -n 1 patched | jq -rj . > got
cmp patch got
printf 'first\n%s\nlast\n' "$after" > changed
tail -n +2 patched > got
cmp changed got
refuse edit rules changed
cat input input > twice
refuse edit rules twice
cat input changed > mixed
refuse edit rules mixed
sed 's/UNDEF/NOP/' rules > reversed
refuse edit reversed input

a=zdecode_ldaxp_aarch64_instrs_memory_exclusive_pair
b=zdecode_ldxp_aarch64_instrs_memory_exclusive_pair
jq -n --arg a "$a" --arg b "$b" '
    "Unpredictable_LDPOVERLAP" as $key |
    ["Constraint_UNKNOWN","Constraint_UNDEF","Constraint_NOP"] as $tests |
    [[0,0,0,$key],[0,$tests[0],$tests[1],0,$tests[2]],
     [range(37) | ["src/instrs64.sail",
        (if .==0 then 29042 elif .==1 then 29128 else . end),
        (if .==0 then $a elif .==1 then $b else "other" end),
        $key,$tests,$tests]],
     [{tag:579,target:$a},{tag:580,target:$b}]]' > sites
jq -nr --arg a "$a" --arg b "$b" '
    range(3449) | (if .==3359 then $a elif .==3448 then $b else "zdecode_other" end) |
    "⟨\"\(.)\",\"zexecute_body\"⟩"' > joins
{
    echo 'def chunk3328 : List Code := ['
    jq -nr 'range(31) | "other"'
    echo 'src/instrs64.sail:29042.1'
    echo 'def chunk3424 : List Code := ['
    jq -nr 'range(24) | "other"'
    echo 'src/instrs64.sail:29128.2'
} > paths
"$reader" bind sites joins paths > uses
jq -c '.[2] | map(.[0:3])' sites > expected
cmp expected uses
for change in '.[2]|=.[1:]' '.[2][0][4]|=reverse' '.[3][0].tag=580' '.[3] += [.[3][0]]'; do
    jq "$change" sites > bad
    refuse bind bad joins paths
done
sed 's/ldxp/ldaxp/' joins > bad
refuse bind sites bad paths
sed 's/29042/29041/' paths > bad
refuse bind sites joins bad
cat paths paths > twice
refuse bind sites joins twice
echo "Checked two policy choices, 37 guarded uses, ten reset observations and twelve refusals"
