#!/bin/sh
# Synthetic headers and parser trees plus the reviewed projected paths.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/profiled_branches
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
mkdir "$work/cases"
cd "$work/cases"
cp "$here"/fixtures/* .
count=0
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    count=$((count+1))
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
"$bin" old base.sail >source
grep -Fq '"layout":[[3,2],[4,3],[5,4],[6,5]]' source
grep -Fq 'stop_guard_path()' source
"$bin" target headers.c.txt >target
grep -Fq 'z_get_PMSIDR_EL1_Type_PBT' target
reject new base.sail
reject reference headers.c.txt
sed 's/let tge_set/let other/' base.sail >bad
reject old bad
sed 's/PAUSED/OTHER/' base.sail >bad
reject old bad
sed 's/zgsz312/other/g' headers.c.txt >bad
reject target bad
sed '/zBranchRecordAllowed(.*);/d' headers.c.txt >bad
reject target bad
cat base.sail base.sail >bad
reject old bad

cat >match <<'EOF'
[["match",["var","k"],[["BranchType_EXCEPTION",[]],["BranchType_ERET",[]],["_",[]]]]]
EOF
test "$("$bin" sample match)" = '[["if",["==",["var","k"],["var","BranchType_EXCEPTION"]],[],[["if",["==",["var","k"],["var","BranchType_ERET"]],[],[]]]]]'
reject buffer match
sed 's/ERET/RESET/' match >bad
reject sample bad
sed 's/"_"/"other"/' match >bad
reject sample bad
printf '%s\n' '[["match",["var","x"],[["SS_Secure",[]],["SS_NonSecure",[]],["SS_Realm",[]],["_",[]]]]]' >owner
"$bin" buffer owner >out
grep -Fq '["var","SS_Realm"]' out
sed 's/SS_NonSecure/SS_Realm/' owner >bad
reject buffer bad

# Compact a stopped arm and redirect jumps into its middle to the stop.
cat >record <<'EOF'
[["test",["var","false"],4],
 ["eval",["call","UpdateBranchRecordBuffer",[]]],
 ["eval",["call","active_path",[]]],
 ["jump",4],
 ["eval",["call","return",[]]]]
EOF
test "$("$bin" lower 0 sail unused record)" = '[[".test (.lit (.bit false)) 1",".stop",".done (.lit .unit)"],[[1,4]],5]'
sed 's/UpdateBranchRecordBuffer/other/' record >bad
reject lower 0 sail unused bad
sed 's/"jump"/"eval"/' record >bad
reject lower 0 sail unused bad
sed 's/"false"/"unknown"/' record >bad
reject lower 0 sail unused bad
printf '%s' '[["eval",["call","return",[["call","StatisticalProfilingEnabled__1",[["var","PSTATE.EL"]]]]]]]' >wrapper
test "$("$bin" lower 6 sail unused wrapper)" = '[[".done (.op .query [.lit (.bits 0)])"],[],1]'
sed 's/PSTATE.EL/PSTATE.OTHER/' wrapper >bad
reject lower 6 sail unused bad
reject lower 7 sail unused wrapper
reject combine wrapper

printf '%s' '[".test q 3",".jump 1",".stop",".done x"]' >initial
printf '%s' '[".test q 2",".jump 0",".done x"]' >short
test "$("$bin" omit 2 initial short)" = true
test "$("$bin" omit 2 initial initial)" = false
reject omit 1 initial short
sed 's/q 3/q 1/' initial >bad
reject omit 2 bad short
sed 's/jump 1/jump 0/' initial >bad
reject omit 2 bad short
sed 's/jump 0/jump 1/' short >bad
reject omit 2 initial bad

# Parse the source text in the rows of a view. The trees and refusals come
# from the independent Python grammar.
for form in sail c; do
    { "$bin" parse "$form" "view.$form.json"; echo; } | cmp - "trees.$form.json"
done
while IFS='|' read -r form edit reason; do
    sed "$edit" "view.$form.json" >bad
    reject parse "$form" bad
    test "$(cat err)" = "$reason" || { echo "different refusal: $(cat err)" >&2; exit 1; }
done <<'EDITS'
sail|s/; }"/; } x"/|trailing profile input
sail|s/let x/let 7/|bad identifier 7
sail|s/ERET/RESET/|
sail|s/SS_Realm/SS_Other/|
c|s/goto case_1/goto case_2/|invalid C destination
c|s/case_1: ;/case_1: ; case_1: ;/|duplicate C label
c|s/zb; }"/zb; } }"/|trailing profile input
c|s/(1)); }"/(1)); } }"/|trailing accessor code
c|s/{ return (/{ goto (/|bad identifier (
EDITS
reject parse other view.c.json

"$bin" profile profile.json >paths.lean
"$bin" guard guard.json >guards.lean
test "$(digest paths.lean)" = 741740c0d80d48d23b90d97f4c748f354d1cf512e6c69f1b7e5d8456fd36b881
test "$(digest guards.lean)" = c59c78d123bdd370a9736d24a329357f586454d5715b4edf91dd78d06dc4215b
for mode in profile guard; do
    sed 's/\.test /.skip /g' "$mode.json" >bad
    reject "$mode" bad
    sed 's/refusals/edits/' "$mode.json" >bad
    reject "$mode" bad
done
sed 's/ranges/shifts/' guard.json >bad
reject guard bad
printf 'Checked both witness modules, the parsed views, 24 edits and %s refusals.\n' "$count"

# Optional, self-contained path checks. The three caller theorems need
# the full trajectory archive. Select the closed definitions and their
# actual tests, omitting all the declarations that import that machine.
if [ -n "${PROFILE_LEAN_BIN:-}" ]; then
    export PATH="$PROFILE_LEAN_BIN:$PATH" LEAN_PATH="$PWD"
    {
        sed -e '/^import BranchInterpreter$/d' -e '/^open BranchHelper$/d' \
            -e '/^open BranchInterpreter (Frame)$/d' -e '/^def commit /,$d' \
            "$here/../BranchProfile.lean"
        echo 'end NiuePay.BranchProfile'
        sed -e '/^import /d' -e 's/^open BranchProfile BranchHelper$/open BranchProfile/' \
            -e '/^theorem caller /,/^$/d' -e '/^theorem cross /,/^$/d' \
            -e '/^#print axioms caller$/d' -e '/^#print axioms cross$/d' paths.lean
        sed -e '/^#print axioms action_eq$/d' -e '/^#print axioms agree$/d' \
            -e '/^import BranchProfile$/d' -e '/^open BranchHelper$/d' \
            -e '/^open BranchInterpreter (Frame)$/,/^\/-- Source ranges/{ /^\/-- Source ranges/!d; }' \
            "$here/../BranchProfileGuards.lean"
        sed -e '/^import /d' -e 's/^open BranchHelper BranchProfileGuards$/open BranchProfileGuards/' \
            -e '/^theorem caller /,/^$/d' -e '/^#print axioms caller$/d' guards.lean
    } >Projected.lean
    test "$(grep -c '^#print axioms ' Projected.lean)" -eq 37
    "$PROFILE_LEAN_BIN/lean" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false \
        -o Projected.olean Projected.lean >report || { cat report >&2; exit 1; }
    cat report
    test "$(grep -c '^.NiuePay\.' report)" -eq 37
    if grep -q 'sorryAx' report; then exit 1; fi
    "$PROFILE_LEAN_BIN/leanchecker" Projected
fi
finished=yes
