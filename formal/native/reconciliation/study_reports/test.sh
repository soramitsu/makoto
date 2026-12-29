#!/bin/sh
# Deterministic clock studies. No retained observations or timed code required.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/study_reports"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
deny() {
    if "$bin" "$1" edit plan >out 2>diagnostic || test -s out; then
        echo "accepted invalid $1 input" >&2
        exit 1
    fi
    grep -Fq "$2" diagnostic
}

# The constant (1,2,1,2) rotations give a speedup of two for either
# order and either clock. This identity was computed by the old reader.
id=f4d8b5bc3cdcaf3ace91d30a356cc7f37d289eaa2ca9a8619eed744b4a999716
jq --arg id "$id" '.clocks |= map($id) | .standard_clocks |= map($id)' "$here/plan.json" >plan
jq -cS '
    def clock: {balanced:2.0, interval95:[2,2], makoto_first:2, rust_first:2};
    def blocks($n):
        [.workloads[] as $w | (1,2) as $i | ("first","repeat") as $r |
         {key:"\($i)/\($r)/\($w)", value:{
            sha256:"synthetic", wins:$n, pooled:true, balanced:true, cpu_balanced:true,
            diagnostic:{wall:clock,cpu:clock,over_twice_cpu:0}}}] | from_entries;
    . as $plan | {trials: ([.standard[] as $k |
        (if $k == "collected-600" then 600 else 120 end) as $n |
        {key:$k, value:{samples:$n, blocks:blocks($n),builds:[.images[] | {images:.}]}}]
        | from_entries), images:[range(4) | $plan.images]}
' plan >studies
"$bin" history studies plan >out
jq -e --arg id "$id" '.consistent and .studies.collected.identity == $id and
    .standard.joint == 144 and .standard.elapsed_wins == 17280 and
    .standard.median_speedup == 2 and (.always_passed|length) == 9' out >/dev/null
jq '.trials."collected-retest".blocks."2/repeat/retail".balanced = false' studies >edit
"$bin" standard edit plan >out
jq -e '(.consistent | not) and .standard.joint == 143 and .workloads.retail.joint == 15 and
    (.always_passed|index("retail")) == null and
    .standard.misses == {"collected-retest/2/repeat/retail":["balanced"]}' out >/dev/null
jq '.trials."collected-600".blocks."1/first/retail".pooled = false' studies >edit
"$bin" standard edit plan >out
jq -e '.consistent and .studies."collected-600".joint == 35 and
    .standard.elapsed_wins == 144*120' out >/dev/null
jq '.trials."collected-retest".samples = 600' studies >edit
deny standard 'wrong comparison shape'
jq 'del(.trials."collected-retest")' studies >edit
deny standard 'incomplete study inventory'
jq '.trials."collected-retest".blocks."2/repeat/retail".sha256 = "different"' studies >edit
deny history 'changed retest clocks'

jq -cS '.trials.collected + {pairs:4320,joint:36}' studies >trial
jq -cS --slurpfile x trial '
    . as $p | ($x[0] | .builds = [$p.replicas[] | {images:.}]) as $rep |
    {trials:[$x[0],$x[0],$rep,$rep], unique:144, checks:[true,true,true,true],
     links:[range(2) as $i | ["slices","chain"] |
        map(. as $k | {key:$k, value:{sections:16, image_sha256:$p.images[$i][$k],
               rebuild_sha256:$p.replicas[$i][$k]}}) | from_entries]}
' plan >four
jq -cS '.trials |= .[:2] | .checks |= .[:2] | .unique = 72' four >two
"$bin" grouped two plan >out
jq -e '.consistent and .overall.pairs == 8640 and
    .overall.execution_order.cpu.rust_first.passed == 72' out >/dev/null
"$bin" replicas four plan >out
jq -e '.consistent and .strict == 144 and .workloads.retail.joint == 16' out >/dev/null
jq '.trials[3].blocks."1/first/carry".diagnostic.cpu.rust_first = 1' four >edit
deny replicas 'inconsistent order gate'
jq '.checks[3] = false' edit >miss
"$bin" replicas miss plan >out
jq -e '(.consistent | not) and .strict == 143 and .overall.joint == 144 and
    .studies.fresh_repeat.strict_misses == {"1/first/carry":["cpu.rust_first"]}' out >/dev/null
jq '.links[0].chain.sections = 15' four >edit
deny replicas 'unqualified reference link'
jq '.trials[1].builds[1].images.chain = "other"' two >edit
deny grouped 'different measured images'
jq '.trials[1].builds[1].batch = "other"' two >edit
deny grouped 'changed builds between studies'
jq '.unique = 143' four >edit
deny replicas 'missing or reused rotation'
jq '.trials[3].blocks."2/repeat/carry".sha256 = "new clock"' four >edit
deny replicas 'different clocks for fresh_repeat'
"$bin" fresh edit plan >out
jq -e '.consistent and .strict == 144' out >/dev/null
# A private link directory. Check the five trusted compilation inputs
# before compilation, then the Mach object before linking.
mkdir build
for file in kernel.c main.rs selfcheck.rs timing.rs oracles.rs kernel.o; do
    printf 'fixture %s\n' "$file" >"build/$file"
    printf '%s %s\n' "$file" "$(shasum -a 256 "build/$file" | cut -d' ' -f1)"
done >pins
jq -Rn '[inputs|split(" ")|{key:.[0],value:.[1]}]|from_entries|{kind:"chain",inputs:.}' <pins >record
mv build/kernel.o object
test "$("$bin" relink-sources record plan build)" = ok
reject_inputs() {
    if "$bin" "$1" record plan build >out 2>diagnostic || test -s out; then
        echo "accepted changed $1 inputs" >&2
        exit 1
    fi
}
reject_inputs relink-object
mv object build/kernel.o
test "$("$bin" relink-object record plan build)" = ok
for file in kernel.c main.rs selfcheck.rs timing.rs oracles.rs kernel.o; do
    cp "build/$file" before
    echo changed >>"build/$file"
    reject_inputs relink-object
    if [ "$file" != kernel.o ]; then reject_inputs relink-sources; fi
    mv before "build/$file"
done

for kind in chain slices; do
    jq --arg kind "$kind" --slurpfile plan plan '
        .+{kind:$kind,compiler:["clang"],linker:["rustc"],batch:("a"*64),rebuilt:("b"*64),
           images:[$plan[0].images[]|{image_sha256:.[$kind],rebuild_sha256:("b"*64),
                                    function_sha256:("a"*64)}]}' record >linked
    "$bin" relink linked plan >out
    jq -e --slurpfile source linked '.==($source[0]|del(.kind,.batch,.rebuilt))' out >/dev/null
    for change in '.images|=reverse' '.images=.images[:1]' '.batch=("c"*64)' '.rebuilt=("d"*64)' \
                  '.images[0].function_sha256="other"' '.images[1].rebuild_sha256="different"' ; do
        jq "$change" linked >edit
        deny relink 'unbound rebuild'
    done
done
echo "study_reports passed"
