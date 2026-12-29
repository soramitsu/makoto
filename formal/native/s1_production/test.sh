#!/usr/bin/env bash
# Reobserve a genuine fixture, then independently change each input boundary.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
s1=$(cd "$here/../../lean/audit/S1" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/s1-production-test.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
source "$s1/production/operations.sh"
if [[ $# -gt 0 && $1 != --release ]]; then S1_PRODUCTION_DRIVER=$1; shift; fi
if [[ $# -gt 1 || (${1:-} != --release && $# -gt 0) ]]; then exit 2; fi
production_init
observer=${S1_PRODUCTION_OBSERVER:-}
if [[ ! $observer ]]; then
    observer="$work/observe"
    compile_observer "$s1/production.rs" "$observer" "$root" 0 production
fi
reject() {
    if "$driver" "$@" > "$work/unexpected" 2> "$work/err"; then
        echo "Invalid $1 input accepted" >&2
        exit 1
    fi
    test ! -s "$work/unexpected"
    grep -q '^invalid S1 production' "$work/err"
}

src="$s1/fixture/src"
good="$work/good"
bad="$work/changed"
observe_case "$good" "$src/main.mkt" "$src/main.spec.mkt" addition 8 "$default_definitions"
sed 's/x + y/x + x/' "$src/main.mkt" > "$work/wrong.mkt"
observe_case "$bad" "$work/wrong.mkt" "$src/main.spec.mkt" addition 8 "$default_definitions"
"$driver" statements "$good/inventory.json" "$default_definitions" "$prelude" > "$work/statements.json"
cmp "$work/statements.json" "$good/statements.json"
reject statements "$good/inventory.json" "$default_definitions" "$good/definitions.txt"
reject observe "$bad/core.json" "$good/inventory.json" "$default_definitions" "$default_definitions" "$prelude" 8 1
reject observe "$good/core.json" "$good/inventory.json" "$default_definitions" "$default_definitions" "$prelude" 7 1
reject observe "$good/core.json" "$good/inventory.json" "$good/main.mkt" "$default_definitions" "$prelude" 8 1

printf '[]' > "$work/empty"
printf '["main::add#s0.overflow.1","main::add#s1.postcondition.1"]' > "$work/opens"
cat > "$work/log" <<'LOG'
{"kind":"witness-cache","searches":8,"replays":6,"rejected":0,"cache_hits":0,"profile":"makoto-linear/4"}
{"kind":"diagnostic","severity":"error","code":"K0201","message":"open obligation `main::add#s0.overflow.1`"}
{"kind":"diagnostic","severity":"error","code":"K0201","message":"open obligation `main::add#s1.postcondition.1`"}
{"kind":"diagnostic","severity":"error","code":"K0301"}
LOG
"$driver" search "$work/log" "$bad/inventory.json" "$work/opens" 1 0 > "$work/refusal"
reject search "$work/log" "$bad/inventory.json" "$work/empty" 1 0
reject search "$work/log" "$bad/inventory.json" "$work/opens" 0 0
sed 's/"replays":6/"replays":7/' "$work/log" > "$work/changed-log"
reject search "$work/changed-log" "$bad/inventory.json" "$work/opens" 1 0
sed -n '1p;3p' "$work/log" > "$work/changed-log"
sed -n '2p;4p' "$work/log" >> "$work/changed-log"
reject search "$work/changed-log" "$bad/inventory.json" "$work/opens" 1 0
head -n 1 "$work/log" > "$work/cache"
cat "$work/cache" >> "$work/log"
reject search "$work/log" "$bad/inventory.json" "$work/opens" 1 0
echo 'Matched eight ordered statements. Rejected nine changes to inputs, search counts and diagnostics.'

# Check a real audit plan as well as the grammar and dependency checks used
# before reading a module, constructing a path or emitting a Lean command.
plans="$s1/render/fixtures"
mkdir "$work/lean"
"$driver" replay-plan drops "$plans/Replay.json" "$plans/Modules.json" "$work/lean" > "$work/summary"
grep -Fxq 'Replayed all modules and audited the assumptions of 50 conclusions.' "$work/summary"
test "$(grep -c '^run_cmd checkNativeProofAxioms ' "$work/lean/Audit.lean")" -eq 50
printf 'Root\nLeaf\n' > "$work/modules"
printf 'Leaf\n' > "$work/support"
printf 'import Leaf\n' > "$work/lean/Root.lean"
: > "$work/lean/Leaf.lean"
"$driver" schedule "$work/lean" "$work/modules" "$work/support" 1 > "$work/order"
printf '0 1 Leaf\n1 0 Root\n' | cmp - "$work/order"
printf 'import Root\n' > "$work/lean/Leaf.lean"
reject schedule "$work/lean" "$work/modules" "$work/support" 1
printf '../Root\n' > "$work/modules"
reject schedule "$work/lean" "$work/modules" "$work/support" 0
printf 'A.b\nA.b\n' > "$work/names"
reject audit "$work/support" "$work/names"
printf 'A.b\n#check Nat\n' > "$work/names"
reject audit "$work/support" "$work/names"

golden="$root/crates/makoto-core/tests/golden"
mkdir "$work/corpus" "$work/changed-golden"
"$driver" corpus "$golden" "$work/corpus" > "$work/paths"
test "$(wc -l < "$work/paths")" -eq 8
cp "$golden/digests.txt" "$work/corpus"
printf '{}' > "$work/corpus/codec.core.json"
reject corpus "$work/corpus" "$work/changed-golden"
echo 'Checked the drop plan, dependency order and eight pinned Core inputs. Rejected five malformed replay inputs.'

invalid_option() {
    local status=0
    bash "$s1/check.sh" "$@" > "$work/out" 2> "$work/usage" || status=$?
    test "$status" -eq 2
    grep -q '^usage: bash check.sh' "$work/usage"
}
invalid_option --jobs 0
invalid_option --jobs 6
invalid_option --jobs -1
invalid_option --jobs t
invalid_option --drops-only --kamotsu "$KAMOTSU"
invalid_option --drops-only --controls
invalid_option --task-rights --controls
invalid_option --reserve-storage --controls
invalid_option --heap-only --task-rights
invalid_option --bogus
echo 'Rejected ten invalid S1 audit invocations.'

# Recheck the nested fixtures and the independent archive inventory without
# consulting the release under test. These commands only plan the proofs.
model="$s1/nested_loan/observer"
for family in plain program regions chain sequence gate; do
    scope="$work/$family"
    mkdir "$scope"
    case "$family" in
        plain) expected=134 ;;
        program) expected=162 ;;
        regions) expected=96 ;;
        chain) expected=103 ;;
        sequence) expected=31 ;;
        gate) expected=19 ;;
    esac
    case "$family" in
        plain|program|regions) action=loan-plan; base="$plans/Replay.json" ;;
        *) action=borrow-plan; base="$model/proofs.json" ;;
    esac
    "$driver" "$action" "$family" "$model/audit.json" "$base" "$model/pins.json" \
        "$model/regions.json" "$scope" > "$scope/summary"
    test "$(grep -c '^run_cmd ' "$scope/Audit.lean")" -eq "$expected"
    cat "$scope/support" "$scope/modules" "$scope/generated" > "$scope/all"
    "$driver" schedule "$scope" "$scope/all" "$scope/support" 0 > "$scope/order"
done
printf '%s\n' '{"kind":"proof-coverage","obligations":[{"replayed":true}]}' > "$work/coverage"
"$driver" loan-coverage "$work/coverage" 0 > "$work/rows"
printf '[{"replayed":true}]' | cmp - "$work/rows"
cat "$work/coverage" "$work/coverage" > "$work/repeated"
reject loan-coverage "$work/repeated" 0
printf '{"kind":"diagnostic"}\n' > "$work/failure"
reject loan-coverage "$work/failure" 0
"$driver" loan-coverage "$work/failure" 1 > "$work/rows"
printf '[{"kind":"diagnostic"}]' | cmp - "$work/rows"
echo 'Checked six nested-loan plans and rejected duplicate and missing coverage reports.'

# The fixed three-line call matrix has its own planner. A nested-loan
# plan takes configuration files and cannot parse these records.
mkdir "$work/calls" "$work/broken-calls"
for ((call=0; call<729; call++)); do
    if ((call < 402)); then verdict=ok; else verdict=E0652; fi
    printf '%s\nfn main() {\n    // call %d\n}\n' "$verdict" "$call"
done >"$work/loans"
"$driver" loan-matrix-plan "$work/loans" "$work/calls" >"$work/checks"
test "$(grep -c ' ok$' "$work/checks")" = 402
test "$(grep -c ' E0652$' "$work/checks")" = 327
grep -qx 'probe-402.mkt E0652' "$work/checks"
grep -qx '    // call 728' "$work/calls/probe-728.mkt"
sed '1s/ok/changed/' "$work/loans" >"$work/bad-verdict"
reject loan-matrix-plan "$work/bad-verdict" "$work/broken-calls"
echo 'Checked 729 call records and rejected an unknown verdict.'

if [[ ${1:-} == --release ]]; then
    verify_release "$good" "$default_definitions" "$work/empty" pure
    verify_release "$bad" "$default_definitions" "$work/opens" pure > "$work/live-refusal"
    cmp "$work/refusal" "$work/live-refusal"
    cat "$work/live-refusal"
fi
