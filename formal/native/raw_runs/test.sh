#!/bin/sh
# test.sh [READER] [--archive CORE DATA [FULL [STATIC [GOALS [VALUES [LOANS [SLICES [VECTORS]]]]]]]]
# Small inputs and their refusals. With archives of the raw records and of the
# calls also check those, and refuse edited copies.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ] && [ "$1" != --archive ]; then
    case $1 in /*) bin=$1;; *) bin=$PWD/$1;; esac
    shift
else
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/raw_runs
fi
reject() {
    code=0
    "$bin" "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! grep -q 'Invalid raw' "$tmp/err"; then
        echo "Expected failure for $*" >&2
        exit 1
    fi
}
printf '%s' '{"z":340282366920938463463374607431768211455,"a":"\u96ea"}' >"$tmp/doc"
printf '%s' '{"a":"雪","z":340282366920938463463374607431768211455}' >"$tmp/expected"
"$bin" "$tmp/doc" canonical | cmp - "$tmp/expected"
printf '%s' '{"a":2,"\u0061":1}' >"$tmp/duplicate"
reject "$tmp/duplicate" canonical
reject "$tmp/doc" canonical extra
# Four ordered runs of 12 programs. The first position chooses a
# branch, the second stops before an action completes.
for program in a b c d e f g h i j k l; do
    for run in 0 1 2 3; do
        printf 'R %s 7 2\nP 0 1 1 0 0 4\nV 3\nA 2\nP 0 1 1 0 1 5\nF %s 2\n' "$program" "$run"
    done
done >"$tmp/events"
{
    printf '['
    for run in 0 1 2 3; do
        if [ "$run" != 0 ]; then printf ','; fi
        printf '[7,2,%s,2,[[0,1,1,0,0,4,2,3],[0,1,1,0,1,5,11,0]]]' "$run"
    done
    printf ']'
} >"$tmp/expected"
for program in a e l; do "$bin" "$tmp/events" traces "$program" | cmp - "$tmp/expected"; done
reject "$tmp/events" traces absent
for edit in '1d' '2d' '4d' '1s/7/x/' '2s/P/A/' '3s/V/Q/' '4s/A/V/' \
            '5s/1 5$/1/' '6s/F/R/' '6s/2$/18446744073709551616/' '6d' "\$d"; do
    sed "$edit" "$tmp/events" >"$tmp/bad"
    reject "$tmp/bad" traces a
done
echo 'Matched three four-run traces. Refused 12 event edits, an absent case, duplicate keys and an extra argument.'
# A tiny arithmetic trace exercises signed right shift separately from
# division, checks the fault site, and includes an invalid integer type.
printf '%s' '{"fns":[{"body":[{"site":3}],"name":{"name":"shr"}}]}' >"$tmp/word"
printf '%s' '[[0,5,[[[[2,"-3","I8"],[2,"1","I8"]],"return",[2,"-2","I8"],2,[]],[[[2,"1","I8"],[2,"8","I8"]],"shift",3,1,[]]]]]' >"$tmp/runs"
[ "$("$bin" "$tmp/word" differences "$tmp/runs")" = 0 ]
sed 's/"-2"/"-1"/;s/"shift",3/"shift",4/' "$tmp/runs" >"$tmp/wrong"
[ "$("$bin" "$tmp/word" differences "$tmp/wrong")" = 2 ]
sed 's/I8/I7/g' "$tmp/runs" >"$tmp/wrong"
reject "$tmp/word" differences "$tmp/wrong"
printf '[]' >"$tmp/wrong"
reject "$tmp/word" differences "$tmp/wrong"
reject "$tmp/wrong" differences "$tmp/wrong"
reject "$tmp/word" swap
reject "$tmp" full
printf 'uncaught exception: int_I8 function 15: Rust return in 2 steps, Lean returned in 2 steps\n' >"$tmp/log"
printf 'Comparison rejected RoundToZero in int_I8: Rust return in 2 steps, Lean returned in 2 steps\n' >"$tmp/line"
"$bin" "$tmp/log" compared RoundToZero int_I8 | cmp - "$tmp/line"
reject "$tmp/log" compared RoundToZero int_U8
printf 'import DataFullNumber\ntheorem countedError : True := by\n  trivial\n\nother\n' >"$tmp/in"
printf 'import DataFullNumber\ntheorem countedError : True := by\n  trivial\nend Makoto.S1.Raw.Full\n' >"$tmp/cut"
"$bin" "$tmp/in" theorem "$here/full.controls.json" ShiftBound | cmp - "$tmp/cut"
printf 'DataFullArith.lean:3:2: error: bad proof\n' >"$tmp/log"
[ "$("$bin" "$tmp/in" theorem "$here/full.controls.json" ShiftBound "$tmp/log")" = 'countedError rejected ShiftBound' ]
printf 'DataFullArith.lean:4:2: error: bad proof\n' >>"$tmp/log"
reject "$tmp/in" theorem "$here/full.controls.json" ShiftBound "$tmp/log"
reject "$tmp/in" lean-edit "$here/full.controls.json" ShiftBound
reject "$tmp/in" lean-edit "$here/full.controls.json" NoSuchChange
reject "$tmp/in" theorem "$here/full.controls.json" NoSuchChange
echo 'Checked scalar arithmetic, source locations and interpreter comparisons.'
# Skip a builtin, count a projection in both verdicts and check that
# the observation names the executable body. Core is canonical.
mkdir "$tmp/validator" "$tmp/goals" "$tmp/changed"
casefile=$tmp/validator/local
core='{"fns":[{"body":null},{"body":[{"kind":{"Drop":{"place":{"proj":[1]}}}}],"name":{"name":"carry"}}]}'
printf '%s' "$core" >"$casefile.accepted.json"
printf '%s' "$core" >"$casefile.refused.json"
printf '%s' '[[[]],[[1,[["return",0,1]]]]]' >"$casefile.accepted.seen"
printf '%s' '[[],[[1,["E0918"]]]]' >"$casefile.refused.seen"
"$bin" "$tmp/validator" static >"$tmp/census"
grep -qF '"functions":{"accepted":1,"refused":1}' "$tmp/census"
grep -qF '"statements":{"Drop":2,"Drop of a part":2}' "$tmp/census"
grep -qF '"codes":{"E0918":1}' "$tmp/census"
for invalid in '[[],[[0,["E0918"]]]]' '[[],[[1,[]]]]' '[[],[[1,["E091X"]]]]'; do
    printf '%s' "$invalid" >"$casefile.refused.seen"
    reject "$tmp/validator" static
done
printf '%s' '[[],[[1,["E0918"]]]]' >"$casefile.refused.seen"
printf '%s' '[[[]],[[1,[]]]]' >"$casefile.accepted.seen"
reject "$tmp/validator" static
printf '%s' "$core" >"$tmp/goals/case.json"
printf '%s' "$core" >"$tmp/goals/outside_push.json"
printf 'function 1\n#s1.postcondition.1 [] [] true\n' >"$tmp/goals/case.goals"
"$bin" "$tmp/goals" goals >"$tmp/summary"
grep -qF '"batches":{"case":{"functions":1,"obligations":1}}' "$tmp/summary"
grep -qF '"classes":{"postcondition":1}' "$tmp/summary"
grep -qF '"outside":["outside_push"]' "$tmp/summary"
printf 'case function 1 differs: 1 obligations, Ukehi 0\n' >"$tmp/log"
[ "$("$bin" "$tmp/goals" contrast "$tmp/log" NoOverflow carry)" = 'Changed Ukehi NoOverflow differs in 1 functions, among them carry' ]
reject "$tmp/goals" contrast "$tmp/log" NoOverflow missing
printf 'case function 1 differs:\n  Lean  #one\n  Ukehi #two\n' >"$tmp/log"
"$bin" "$tmp/goals" contrast "$tmp/log" Changed carry >/dev/null
sed 's/function 1/function 7/' "$tmp/log" >"$tmp/other"
reject "$tmp/goals" contrast "$tmp/other" Changed carry
reject "$tmp/goals" changed-goals "$tmp/goals" "$tmp/changed"
for invalid in 'function 0' 'function 1\n#bad' 'function 1\nfunction 1'; do
    printf '%b\n' "$invalid" >"$tmp/goals/case.goals"
    reject "$tmp/goals" goals
done
echo 'Checked validator coverage, Ukehi counts, function identities and mismatch diagnostics.'
# One executable body after a builtin. A sidecar is mandatory on every
# accepted batch once any sidecar is present.
mkdir "$tmp/calls" "$tmp/split"
group=$tmp/calls/case_pair.accepted
printf '%s' "$core" >"$group.json"
printf '%s' '[[1,5,[[]],[[]],[["return",0,1]]]]' >"$group.seen"
printf '%s' '[[1,2,[0]]]' >"$group.duty"
"$bin" "$tmp/calls" calls >"$tmp/summary"
grep -qF '"goals":[1,1,0]' "$tmp/summary"
grep -qF '"groups":{"accepted":1}' "$tmp/summary"
"$bin" "$tmp/calls" pack-duty case_pair.accepted >"$tmp/record"
"$bin" "$tmp/split" unpack-duty case_pair.accepted "$tmp/record"
for ext in json seen duty; do cmp "$group.$ext" "$tmp/split/case_pair.accepted.$ext"; done
reject "$tmp/split" unpack-duty case_pair.accepted "$tmp/record"
reject "$tmp/split" unpack case_pair.accepted "$tmp/record"
cp "$group.json" "$tmp/calls/case_other.accepted.json"
cp "$group.seen" "$tmp/calls/case_other.accepted.seen"
reject "$tmp/calls" calls
for invalid in '[]' '[[0,1,[[]],[],[]]]' '[[1,1,[["E0904"]],[],[]]]' '[[1,1,[[]],[[]],[]]]'; do
    printf '%s' "$invalid" >"$tmp/split/case_pair.accepted.seen"
    reject "$tmp/split" calls
done
printf 'case_pair.accepted function 1 accepted by Rust only: \n' >"$tmp/log"
printf 'case_pair.accepted group 1 accepted by Rust: 0 returns 0 faults 0 limits 1 invalid 0 unmet 1 internal\nFinished.\n' >>"$tmp/log"
[ "$("$bin" "$tmp/log" call-validator Changed pair)" = 'Changed validator Changed: Rust alone accepts 1 functions. Ill-formed runs in case_pair.' ]
reject "$tmp/log" call-validator Changed 'pair another'
sed 's/1 invalid/0 invalid/' "$tmp/log" >"$tmp/bad"
reject "$tmp/bad" call-validator Changed pair
printf 'case_pair.accepted function 1 accepted by Rust only: \n' >"$tmp/log"
reject "$tmp/log" call-record OtherDepth pair
printf 'uncaught exception: case_pair.accepted group 1 row 3: Rust depth in 2 steps, Lean limit at 1 in 2 steps\n' >>"$tmp/log"
"$bin" "$tmp/log" call-record OtherDepth pair >"$tmp/answer"
grep -qF 'Comparison rejected OtherDepth: case_pair.accepted group 1 row 3:' "$tmp/answer"
reject "$tmp/log" call-record OtherDepth other
printf 'uncaught exception: case_pair.accepted unrelated failure\n' >"$tmp/bad"
reject "$tmp/bad" call-record OtherDepth pair
# A folder without the generators, the plans or a report.
reject "$tmp/calls" call-production
reject "$tmp/calls" call-inputs "$tmp/calls" values
for op in finish-calls archive-calls; do reject "$tmp/calls" "$op" "$tmp/calls" "$tmp/calls" values; done
echo 'Checked group order, duties, sidecar bytes and targeted validator and VM failures.'
# The report of a run records the sources of its generator. A later change of
# them is named, with the command that compares the generated files. Nothing
# else may differ: a malformed record and an unknown kind are refused.
kinds='control data full static goals values loans slices vectors'
raw=formal/native/raw_runs tree=$tmp/tree
mkdir -p "$tree/std" "$tmp/noted"
for part in observe goal_changes generate; do mkdir -p "$tree/$raw/$part"; done
sources() {
    rm -f "$tree/std/"*
    for module do printf '%s\n' "$module" >"$tree/std/${module%%=*}.mkt"; done
    for place in observe goal_changes generate; do
        for module do printf 'std/%s\n' "${module%%=*}"; done >"$tree/$raw/$place/modules.txt"
    done
}
for kind in $kinds; do
    case $kind in
        goals) part=goal_changes measured=goal-production command=goals;;
        values|loans|slices|vectors) part=generate measured=call-production command="calls --family $kind";;
        *) part=observe measured=production command=$kind;;
    esac
    sources a b
    printf '{"production":%s,"report":{}}' "$("$bin" "$tree" "$measured")" >"$tmp/noted/report.json"
    "$bin" "$tmp/noted" sources-since "$tree" "$kind" >"$tmp/answer"
    [ ! -s "$tmp/answer" ]
    sources a=2 c
    "$bin" "$tmp/noted" sources-since "$tree" "$kind" >"$tmp/answer"
    for line in 'std/a.mkt has changed.' 'std/b.mkt is gone.' 'std/c.mkt is new.' "$raw/$part/modules.txt has changed." \
                "  sh $raw/run.sh $command --generated NEW"; do
        grep -qxF -- "$line" "$tmp/answer" || { echo "$kind does not name: $line" >&2; exit 1; }
    done
    [ "$(wc -l <"$tmp/answer")" -eq 6 ]
    cp "$tmp/noted/report.json" "$tmp/wanted"
    for edit in 's/:"[0-9a-f]/:"x/' 's/:"[0-9a-f]/:"/' 's/:"[0-9a-f]/:"A/' 's/"production":{[^}]*}/"production":{}/' 's/"production"/"other"/'; do
        sed "$edit" "$tmp/wanted" >"$tmp/noted/report.json"
        if cmp -s "$tmp/wanted" "$tmp/noted/report.json"; then echo "Nothing to edit: $edit" >&2; exit 1; fi
        reject "$tmp/noted" sources-since "$tree" "$kind"
    done
    cp "$tmp/wanted" "$tmp/noted/report.json"
    reject "$tmp/noted" sources-since "$tree" other
    reject "$tmp/noted" sources-since "$tmp/noted" "$kind"
done
echo 'Named changed, lost and new sources of the generators of nine kinds. Refused malformed records.'
# compare.sh with digests of its own. Each kind has one folder of its generator
# and one of a changed generator.
mkdir "$tmp/own" "$tmp/files" "$tmp/files/generated" "$tmp/files/changed" "$tmp/files/changed/Edit"
cp "$here/compare.sh" "$tmp/own/"
printf '1\n' >"$tmp/files/generated/a"
printf '2\n' >"$tmp/files/generated/b"
printf '3\n' >"$tmp/files/changed/Edit/a"
for kind in $kinds; do
    grep -q "^$kind " "$here/generated.txt" || { echo "generated.txt has no $kind" >&2; exit 1; }
    for part in generated changed/Edit; do
        printf '%s %s %s\n' "$kind" "$part" "$(cd "$tmp/files/$part" && LC_ALL=C shasum -a 256 -- * | shasum -a 256 | cut -d' ' -f1)"
    done
done >"$tmp/own/generated.txt"
differs() {
    code=0
    sh "$tmp/own/compare.sh" "$1" "$tmp/files" >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! grep -q "$2" "$tmp/err"; then echo "compare.sh accepted $1: $3" >&2; exit 1; fi
}
for kind in $kinds; do
    sh "$tmp/own/compare.sh" "$kind" "$tmp/files" >/dev/null
    printf '4\n' >"$tmp/files/generated/b"
    differs "$kind" 'in generated are not the stored' 'a changed file'
    rm "$tmp/files/generated/b"
    differs "$kind" 'in generated are not the stored' 'a missing file'
    printf '2\n' >"$tmp/files/generated/b"
    printf '3\n' >"$tmp/files/changed/Edit/b"
    differs "$kind" 'in changed/Edit are not the stored' 'an additional file'
    rm "$tmp/files/changed/Edit/b"
    mkdir "$tmp/files/changed/Other"
    differs "$kind" 'has 2 changed generators' 'an additional changed generator'
    rmdir "$tmp/files/changed/Other"
    sh "$tmp/own/compare.sh" "$kind" "$tmp/files" >/dev/null
done
differs other 'has no other' 'an unknown kind'
echo 'Refused changed, missing and additional generated files of nine kinds.'
[ "$#" -gt 0 ] || exit 0
[ "$#" -ge 3 ] && [ "$#" -le 10 ] && [ "$1" = --archive ] || exit 1
export S1_RAW_RUNS="$bin"
root=$here/../../..
core=$2 data=$3 full=${4:-} static=${5:-} goals=${6:-}
values=${7:-} loans=${8:-} slices=${9:-} vectors=${10:-}
sh "$here/run.sh" control --archive "$core"
sh "$here/run.sh" data --archive "$data" --parent "$core"
if [ -n "$full" ]; then sh "$here/run.sh" full --archive "$full"; fi
if [ -n "$static" ]; then sh "$here/run.sh" static --archive "$static"; fi
if [ -n "$goals" ]; then sh "$here/run.sh" goals --archive "$goals"; fi
mkdir "$tmp/core" "$tmp/data" "$tmp/edited"
cp -R "$core/observed" "$tmp/core/"
cp -R "$data/previous" "$data/actual" "$tmp/data/"
"$bin" "$tmp/core/observed" control >"$tmp/before"
"$bin" "$tmp/data" data >"$tmp/results"
printf '\n' >>"$tmp/core/observed/trap.runs"
reject "$tmp/core/observed" control
cp "$tmp/data/actual/fields.runs" "$tmp/data/previous/"
reject "$tmp/data" data
echo 'Refused a changed control transcript and a lost ownership diagnostic.'
# A record with one other result, with a changed file and with other modules.
cp -R "$core/observed" "$tmp/edited/"
for edit in 's/"positions": 1046/"positions": 1047/' 's/Audited 347/Audited 346/' 's/16 refused edits/15 refused edits/' \
            's/"toolchain\/interp\/int_exec.mkt": "[0-9a-f]/"toolchain\/interp\/int_exec.mkt": "x/'; do
    sed "$edit" "$core/report.json" >"$tmp/edited/report.json"
    if cmp -s "$core/report.json" "$tmp/edited/report.json"; then echo "Nothing to edit: $edit" >&2; exit 1; fi
    reject "$tmp/edited" archive-control "$root" "$here"
done
cp "$core/report.json" "$tmp/edited/"
"$bin" "$tmp/edited" archive-control "$root" "$here" >/dev/null
cp "$tmp/edited/observed/nest.runs" "$tmp/edited/observed/trap.runs"
reject "$tmp/edited" archive-control "$root" "$here"
echo 'Refused four edited reports and an exchanged run.'
# A copy of a larger record with one other result, one other module, one
# changed observation and one missing observation.
altered_copies() {
    kind=$1 archive=$2 result=$3 module=$4 observation=$5
    shift 5
    copy=$tmp/$kind-copy
    mkdir "$copy"
    for part do cp -R "$archive/$part" "$copy/"; done
    cp "$archive/report.json" "$copy/"
    "$bin" "$copy" "archive-$kind" "$root" "$here" >/dev/null
    for edit in "$result" "s|\"$module\": \"[0-9a-f]|\"$module\": \"x|"; do
        sed "$edit" "$archive/report.json" >"$copy/report.json"
        if cmp -s "$archive/report.json" "$copy/report.json"; then echo "Nothing to edit: $edit" >&2; exit 1; fi
        reject "$copy" "archive-$kind" "$root" "$here"
    done
    cp "$archive/report.json" "$copy/"
    sed '1,2s/1/2/' "$archive/$observation" >"$copy/$observation"
    if cmp -s "$archive/$observation" "$copy/$observation"; then echo "Nothing to edit in $observation" >&2; exit 1; fi
    reject "$copy" "archive-$kind" "$root" "$here"
    rm "$copy/$observation"
    reject "$copy" "archive-$kind" "$root" "$here"
    echo "Refused two edited reports, a changed and a missing observation of the $kind record."
}
[ -z "$full" ] || altered_copies full "$full" 's/Matched 37756/Matched 37757/' toolchain/interp/int_exec.mkt \
    actual/enum_look.runs actual changed
[ -z "$static" ] || altered_copies static "$static" 's/Audited 1286/Audited 1287/' toolchain/validate/val_flow.mkt \
    generated/case_join_agree.accepted.seen earlier generated changed
[ -z "$goals" ] || altered_copies goals "$goals" 's/"spec_wf": 7706/"spec_wf": 7707/' toolchain/obligations/ob_wd.mkt \
    generated/case_000.goals generated changed
# The calls take their plans from another directory.
planner=$root/formal/lean/audit/S1/data_cases
schedule() {
    mkdir "$tmp/plans-$1"
    cp "$here/"*.sh "$here/generated.txt" "$planner/replay/$1."* "$planner/plans.json" "$tmp/plans-$1/"
}
# A copy of the checkout with one file more in the folder of the generator. The
# record passes and the file is named on standard error. A changed Lean module
# and a changed generated file are still refused, each by the reader alone.
checkout=$tmp/checkout
mkdir "$checkout"
for op in production goal-production call-production; do
    "$bin" "$root" "$op" >"$tmp/part"
    jq -r 'keys[]' "$tmp/part"
done >"$tmp/names"
(cd "$root"
 ls formal/lean/Makoto/*.lean formal/lean/audit/S1/*.lean formal/lean/audit/NativeProof/CoreJson.lean formal/native/windows/CoreBytes.lean) >>"$tmp/names"
sort -u "$tmp/names" >"$tmp/part"
tar -cf "$tmp/checkout.tar" -C "$root" -T "$tmp/part"
tar -xf "$tmp/checkout.tar" -C "$checkout"
later() {
    kind=$1 archive=$2 part=$3 module=$4 observation=$5 plans=$6 last=$7
    case $kind in values|loans|slices|vectors) op=calls command="calls --family $kind";; *) op=$kind command=$kind;; esac
    set -- "$checkout" "$plans"
    [ -z "$last" ] || set -- "$@" "$last"
    added=$raw/$part/later.txt
    echo later >"$checkout/$added"
    "$bin" "$archive" "archive-$op" "$@" >"$tmp/out" 2>"$tmp/err"
    for line in "$added is new." "  sh $raw/run.sh $command --generated NEW"; do
        grep -qxF -- "$line" "$tmp/err" || { echo "$kind does not name: $line" >&2; exit 1; }
        if grep -qxF -- "$line" "$tmp/out"; then echo "$kind has a notice on standard output" >&2; exit 1; fi
    done
    rm "$checkout/$added"
    lean=$checkout/formal/lean/audit/S1/$module.lean
    cp "$lean" "$tmp/module"
    printf '\n' >>"$lean"
    refused "$archive" "$@"
    cp "$tmp/module" "$lean"
    copy=$tmp/later-$kind
    mkdir "$copy"
    for entry in report.json observed previous actual earlier generated changed; do
        [ ! -e "$archive/$entry" ] || cp -R "$archive/$entry" "$copy/"
    done
    "$bin" "$copy" "archive-$op" "$@" >/dev/null 2>&1
    sh "$here/compare.sh" "$kind" "$copy" >/dev/null
    printf ' ' >>"$copy/$observation"
    refused "$copy" "$@"
    if sh "$here/compare.sh" "$kind" "$copy" >/dev/null 2>&1; then echo "compare.sh accepted a changed $observation" >&2; exit 1; fi
    rm -r "$copy"
    echo "Named a later source of the $kind record. Refused a changed Lean module and a changed generated file."
}
refused() {
    folder=$1
    shift
    code=0
    "$bin" "$folder" "archive-$op" "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || ! grep -q 'Invalid raw' "$tmp/err"; then
        echo "The $kind record was accepted with a change" >&2
        exit 1
    fi
}
later control "$core" observe RawRun observed/trap.runs "$here" ''
later data "$data" observe DataRun actual/fields.runs "$here" "$core"
[ -z "$full" ] || later full "$full" observe DataFullRun actual/enum_look.runs "$here" ''
[ -z "$static" ] || later static "$static" observe DataStaticRun generated/case_join_agree.accepted.seen "$here" ''
[ -z "$goals" ] || later goals "$goals" goal_changes DataGoalGen generated/case_000.goals "$here" ''
for kind in values loans slices vectors; do
    case $kind in
        values) archive=$values case=dropped_after module=DataCallRun;;
        loans) archive=$loans case=place_payload module=DataLoanInstance;;
        slices) archive=$slices case=slice_whole module=DataSliceInstance;;
        vectors) archive=$vectors case=remove_checked module=DataVecInstance;;
    esac
    [ -n "$archive" ] || continue
    sh "$here/run.sh" calls --family "$kind" --archive "$archive"
    schedule "$kind"
    name=$(cd "$archive" && ls "generated/case_$case".*.seen)
    later "$kind" "$archive" generate "$module" "$name" "$tmp/plans-$kind" "$kind"
done
