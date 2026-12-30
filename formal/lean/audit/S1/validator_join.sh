#!/bin/sh
# Prepare the named Lean probe inputs with the native drivers. Only the
# copy of the Rust validator in this disposable tree sees the extra test.
set -eu
set -f
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
usage() { echo 'usage: validator_join.sh --checked CALL_OBLIGATIONS --work NEW'; }
fail() { echo "$*" >&2; exit 1; }
checked='' work=''
while [ "$#" -gt 0 ]; do
    case "$1" in --help|-h) usage; exit 0 ;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || { usage >&2; exit 2; }
    case "$1" in
        --checked) checked=$2 ;;
        --work) work=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
[ -n "$work" ] && [ -n "$checked" ] || { usage >&2; exit 2; }
checked=$(CDPATH='' cd -- "$checked" && pwd -P)
parent=$(CDPATH='' cd -- "$(dirname "$work")" && pwd -P)
case "$parent" in "$root/crates"|"$root/crates/"*) fail 'work inside Rust sources' ;; esac
mkdir -- "$work"
work=$(CDPATH='' cd -- "$work" && pwd -P)
build() { sh "$here/service_build.sh" "$1" "$work/tools"; }
package=${S1_PACKAGE:-$(build s1_package)}
calls=${S1_CALLS:-$(build s1_calls)}
comparison=${S1_COMPARISON:-$(build s1_comparison)}
validator=${S1_VALIDATOR:-$(build s1_validator)}
for file in roots layers targets; do "$validator" join-plan "$file" >"$work/$file"; done
"$package" collect "$work/roots" "$here" "$work" >"$work/modules"
{
    cat "$work/layers"
    printf '%s\n' ValidatorBridgeJoinProbe ValidatorBridgeJoinBranchProbe ValidatorBridgeJoinNestedProbe ValidatorBridgeJoinHostProbe ValidatorBridgeJoinTraceProbe
} >"$work/local"
while IFS= read -r module; do
    grep -Fqx "$module $module.lean" "$work/modules" || fail "missing join module $module"
done <"$work/local"
while read -r module rel; do
    if grep -Fqx "$module" "$work/local"; then continue; fi
    cmp "$checked/$rel" "$work/$rel" || fail "changed checked parent $rel"
    obj=${rel%.lean}.olean
    [ -f "$checked/$obj" ] || fail "missing parent object $rel"
    ln -s "$checked/$obj" "$work/$obj"
done <"$work/modules"

"$calls" theorems "$work/layers" "$work/layers" "$work/targets" >"$work/check.lean"
sh "$root/formal/native/s1_package/replay.sh" "$work" "$work" 1
cat "$work/audit"
probe() (
    cd "$work"
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    module=$1
    shift
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$module.lean" "$@" 2>&1
)
probe ValidatorBridgeJoinProbe >"$work/joins" || { tail -c 3500 "$work/joins" >&2; exit 1; }
probe ValidatorBridgeJoinBranchProbe >"$work/branches" || { tail -c 3500 "$work/branches" >&2; exit 1; }
probe ValidatorBridgeJoinNestedProbe --rows >"$work/nested" || { tail -c 3500 "$work/nested" >&2; exit 1; }
fixtures=$root/formal/native/s1_validator/fixture
gzip -dc "$fixtures/nested.jsonl.gz" >"$work/expected-nested"
cmp "$work/expected-nested" "$work/nested" || fail 'changed nested programs'
"$comparison" packages windows-release >"$work/packages"
names=$(cat "$work/packages")
set --
for name in $names; do
    cp "$checked/$name.json" "$work/$name.json"
    set -- "$@" "$work/$name.json"
done
probe ValidatorBridgeJoinNestedProbe "$@" >"$work/selection" || { tail -c 3500 "$work/selection" >&2; exit 1; }
cmp "$fixtures/nested.txt" "$work/selection" || fail 'changed slot coverage or execution cutoffs'
cat "$work/selection"
probe ValidatorBridgeJoinHostProbe "$@" >"$work/host-selection" || { tail -c 3500 "$work/host-selection" >&2; exit 1; }
cmp "$fixtures/host.txt" "$work/host-selection" || fail 'changed call coverage or closure controls'
cat "$work/host-selection"
probe ValidatorBridgeJoinTraceProbe "$@" >"$work/windows" || { tail -c 3500 "$work/windows" >&2; exit 1; }
gzip -dc "$fixtures/windows.jsonl.gz" >"$work/expected-windows"
cmp "$work/expected-windows" "$work/windows" || fail 'changed Windows statement observations'
"$validator" join-rows "$work/windows" 15 >"$work/original-windows" || fail 'incomplete Windows table'
"$validator" join-rows "$work/joins" 11 >"$work/original-rows" || fail 'incomplete join table'
"$validator" join-rows "$work/branches" 12 >"$work/original-branches" || fail 'incomplete branch table'

"$validator" join-rows "$work/nested" 13 >"$work/original-nested" || fail 'incomplete nested table'

src=$work/source
"$validator" sources "$root" >"$work/before"
mkdir "$src"
cp "$root/Cargo.toml" "$root/Cargo.lock" "$src/"
tar -cf "$work/crates.tar" --exclude .git --exclude target -C "$root" crates
tar -xf "$work/crates.tar" -C "$src"
rm "$work/crates.tar"
tests=$src/crates/makoto-validate/src/validate/tests.rs
cp "$here/validator_join.rs" "$work/observer.rs"
"$validator" join-source "$work/before" "$tests" "$work/observer.rs" >"$work/frozen" || fail 'changed tests'
{ printf '\n'; cat "$work/observer.rs"; } >>"$tests"
snapshot() {
    "$validator" sources "$src" >"$work/current"
    cmp "$work/frozen" "$work/current" || fail 'unexpected validator edits'
    "$validator" sources "$root" >"$work/live"
    cmp "$work/before" "$work/live" || fail 'changed validator or test'
    cmp "$here/validator_join.rs" "$work/observer.rs" || fail 'changed validator or test'
}
snapshot

export CARGO_TARGET_DIR="$work/target"
export MAKOTO_WINDOWS_DIR="$work" MAKOTO_WINDOWS_ROWS="$work/windows.jsonl"
export MAKOTO_NESTED_ROWS="$work/nested.jsonl"
export MAKOTO_JOIN_ROWS="$work/rows.jsonl" MAKOTO_BRANCH_ROWS="$work/branches.jsonl"
compare() {
    cp "$work/original-rows" "$MAKOTO_JOIN_ROWS"
    cp "$work/original-branches" "$MAKOTO_BRANCH_ROWS"
    cp "$work/original-windows" "$MAKOTO_WINDOWS_ROWS"
    cp "$work/original-nested" "$MAKOTO_NESTED_ROWS"
    case "$1" in
        11) ;;
        16|17|18|19) "$validator" join-rows "$work/original-windows" "$1" >"$MAKOTO_WINDOWS_ROWS" ;;
        14) "$validator" join-rows "$work/original-nested" "$1" >"$MAKOTO_NESTED_ROWS" ;;
        7|8|9|10) "$validator" join-rows "$work/original-branches" "$1" >"$MAKOTO_BRANCH_ROWS" ;;
        *) "$validator" join-rows "$work/original-rows" "$1" >"$MAKOTO_JOIN_ROWS" ;;
    esac
    rc=0
    (
        cd "$src" || exit 1
        cargo test -q --locked --offline -j2 -p makoto-validate --lib \
            validate::tests::s1_join_rows -- --exact --nocapture
    ) >"$work/rust-$1.log" 2>&1 || rc=$?
    "$validator" join-check "$work/rust-$1.log" "$1" "$rc" || {
        tail -c 2500 "$work/rust-$1.log" >&2
        exit 1
    }
}
compare 11
for trial in 0 1 2 3 4 5 6 7 8 9 10 14 16 17 18 19; do compare "$trial"; done
compare 11 >/dev/null
snapshot
mkdir "$work/after"
"$package" collect "$work/roots" "$here" "$work/after" >"$work/after/modules"
cmp "$work/modules" "$work/after/modules" || fail 'changed proof inputs'
while read -r module rel; do
    cmp "$work/after/$rel" "$work/$rel" || fail "changed source $rel"
    if grep -Fqx "$module" "$work/local"; then continue; fi
    cmp "$work/$rel" "$checked/$rel" || fail "changed dependency $rel"
done <"$work/modules"
for file in "$@"; do cmp "$file" "$checked/${file##*/}" || fail 'changed Windows input'; done
echo 'Rejected changes to both arm exits, the joined exit and the branch and nested verdicts.'
echo 'Rejected an invented exit, five shortened state fields and a changed hole mark.'
echo 'Rejected a changed Windows slot, initial bit, statement exit bit and missing last observation.'
