#!/bin/sh
# Each reference covers the complete ordered map of generated Lean files.
# A nonzero Core slot checks that a binder position never substitutes for it.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ] || [ "$1" = --observed ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/s1_echo_rows
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
    shift
fi
if [ "$#" != 0 ]; then
    test "$#" = 3 && test "$1" = --observed || exit 2
    observed=$(CDPATH='' cd -- "$2" && pwd)
    proof=$(CDPATH='' cd -- "$3" && pwd)
fi
cd "$work"
reject() {
    status=0
    "$bin" "$@" >unexpected 2>diagnostic || status=$?
    test "$status" = 1
    test -s diagnostic
    test ! -s unexpected
}
row() {
    printf 'v 7 .MathInt\nh (.prop true)\nc (.prop true)\n'
}
while read -r job owner count digest; do
    jq -cn --arg owner "$owner" --argjson n "$count" '
        [range($n) | {item:$owner,id:($owner+"#"+tostring),raw:"∀ (v : Int),\n  (h1 : True) →\n  True"}]' >"$job.rows"
    i=0
    while [ "$i" -lt "$count" ]; do row; i=$((i+1)); done >syntax
    "$bin" "$job" syntax "$job.rows" >modules
    printf '%s  modules\n' "$digest" | shasum -a 256 -c - >/dev/null
    for head in 'v 7 .Bool' 'v 2 .Unknown' 'h ?' 'x (.prop true)' 'h (.bin ? .nil .nil)'; do
        { printf '%s\n' "$head"; cat syntax; } >bad
        reject "$job" bad "$job.rows"
    done
    tail -n +4 syntax >bad
    reject "$job" bad "$job.rows"
    { cat syntax; row; } >bad
    reject "$job" bad "$job.rows"
    { cat syntax; printf 'v 7 .MathInt\n'; } >bad
    reject "$job" bad "$job.rows"
    for change in 'del(.[0])' '.[1].raw|=sub("Int";"Bool")' '.[0].raw|=sub("h1";"h2")' \
                  '.[0].raw="∀ (v : Int),\n  True"' '.[0].item="other"'; do
        jq "$change" "$job.rows" >bad
        reject "$job" syntax bad
    done
done <<'ROWS'
Parse echo::parse_port 40 0027d7faa45847bccb261104e5cec2085ce295ea87ed0249f69991622cf43e1d
Shift main::shift 27 4d14994e80f701fe85bbef0903cb30f27ceb6e3baf11b83802596787a3841c9f
Frame lines::frame 33 de877ea7ad2b001c92c1f316909068cb89b1bf13ade122bc7e02e242d937c5cc
ROWS
jq -s 'add+[range(133)|{item:"other",id:("other#"+tostring)}]' Parse.rows Shift.rows Frame.rows >all
plans=$here/plans.json
for job in echo-model echo-rows ports; do
    "$bin" plan "$job" all "$plans" >plan.json
    case "$job" in
        echo-model) jq -e '(.tables|length)==0 and (.proof.probes|length)==2' plan.json >/dev/null ;;
        echo-rows) jq -e '[.tables[].slot]==[17,6,20] and (.proof.probes|length)==9
                          and (.proof.probes.EchoSubsetProbe|length)==2' plan.json >/dev/null ;;
        ports) jq -e '[.tables[].slot]==[17] and (.proof.probes|length)==2' plan.json >/dev/null ;;
    esac
    jq '.[0].id=.[1].id' all >bad
    reject plan "$job" bad "$plans"
    jq 'del(.[1])' all >bad
    reject plan "$job" bad "$plans"
done
jq '.[1].item="other"' all >bad
reject plan echo-rows bad "$plans"
reject plan ports bad "$plans"
reject plan other all "$plans"
jq '[to_entries[] | .value+{kind:(if .key<189 then "function" else "example" end)}]' all >claims
jq '{bodies:[range(16)], goals:.}' claims >transcript
jq '[.[:189][].id]|reverse' claims >matched
"$bin" inventory claims transcript matched >result
test "$(cat result)" = ok
for edit in 'del(.bodies[0])' 'del(.goals[0])' '.goals[1].kind="example"' '.goals[0].id="stale"'; do
    jq "$edit" transcript >bad
    reject inventory claims bad matched
done
for edit in 'del(.[0])' '.[0]=.[1]' '.[0]="other#132"'; do
    jq "$edit" matched >bad
    reject inventory claims transcript bad
done
echo 'Checked Echo proof tables, slot selections, syntax, binders and carrier mismatches.'
if [ "$#" = 0 ]; then exit 0; fi

# Compare the full maps emitted by the original generator on the reviewed
# observations. Use the independent Lean syntax printer for every slot.
jq -en --slurpfile u "$observed/echo.ukehi" --slurpfile s "$observed/echo.statements" '
    $u[0].goals as $goals | $s[0].claims as $raw |
    select(($goals|length)==233 and ($raw|length)==233) |
    [range(233) as $i | $goals[$i] + {raw:$raw[$i]}]' >all
"$bin" plan echo-rows all "$plans" >plan.json
ulimit -s "$(ulimit -H -s)"
export LEAN_PATH="$proof" LEAN_NUM_THREADS=1
while read -r job slot digest; do
    jq -e --arg job "$job" --argjson slot "$slot" '
        .tables[] | select(.name==$job and .slot==$slot) | .rows' plan.json >rows
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run \
        "$here/../../lean/audit/S1/EchoRowSyntax.lean" "$observed/echo.json" "$slot" >syntax
    "$bin" "$job" syntax rows >modules
    printf '%s  modules\n' "$digest" | shasum -a 256 -c - >/dev/null
    echo "Matched all $job modules for Echo slot $slot."
done <<'OBSERVED'
Parse 17 16f845c7b2bc0a072e1f660affb990df6e84e888372f72c7c8384ef4f417290f
Shift 6 51017104273bdc1a4aed1546c1a2a0a602d279498bb75926f8e2c8f400e82b5a
Frame 20 ae3c58980ec025a2d82adbbe0016bcb02fcd8db027758131af651d34c1bb8727
OBSERVED
