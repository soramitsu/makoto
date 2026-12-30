#!/bin/sh
# The proof imports both the completed join comparison and the
# previously checked Echo libraries. Recheck their source bytes.
set -eu
set -f
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
usage() { echo 'usage: validator_service.sh --checked ECHO_AUDIT --join JOIN_AUDIT --work NEW'; }
fail() { echo "$*" >&2; exit 1; }
checked='' join='' work=''
while [ "$#" -gt 0 ]; do
    case "$1" in --help|-h) usage; exit 0 ;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || { usage >&2; exit 2; }
    case "$1" in
        --checked) checked=$2 ;;
        --join) join=$2 ;;
        --work) work=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
[ -n "$work" ] && [ -n "$checked" ] && [ -n "$join" ] || { usage >&2; exit 2; }
checked=$(CDPATH='' cd -- "$checked" && pwd -P)
join=$(CDPATH='' cd -- "$join" && pwd -P)
parent=$(CDPATH='' cd -- "$(dirname "$work")" && pwd -P)
case "$parent" in "$root/crates"|"$root/crates/"*) fail 'work inside Rust sources' ;; esac
mkdir -- "$work"
work=$(CDPATH='' cd -- "$work" && pwd -P)
build() { sh "$here/service_build.sh" "$1" "$work/tools"; }
package=${S1_PACKAGE:-$(build s1_package)}
calls=${S1_CALLS:-$(build s1_calls)}
validator=${S1_VALIDATOR:-$(build s1_validator)}

printf '%s\n' ValidatorBridgeJoinServiceProbe ValidatorBridgeJoinServiceTransfer >"$work/roots"
printf '%s\n' ValidatorBridgeJoinService ValidatorBridgeJoinHandles ValidatorBridgeJoinServiceTransfer >"$work/layers"
"$package" collect "$work/roots" "$here" "$work" >"$work/modules"
while read -r module rel; do
    if grep -Fqx "$module" "$work/layers" || [ "$module" = ValidatorBridgeJoinServiceProbe ]; then continue; fi
    src=$join
    if [ ! -f "$src/$rel" ]; then src=$checked; fi
    cmp "$src/$rel" "$work/$rel" || fail "changed parent $rel"
    obj=${rel%.lean}.olean
    [ -f "$src/$obj" ] || fail "missing checked object $obj"
    ln -s "$src/$obj" "$work/$obj"
done <"$work/modules"
for name in complete lock increment wake agreed sampled checked original handoff spawn detach; do
    echo "Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service.$name"
done >"$work/targets"
"$calls" theorems "$work/layers" "$work/layers" "$work/targets" >"$work/check.lean"
mkdir "$work/logs"
cp "$work/layers" "$work/check.lean" "$work/logs/"
sh "$root/formal/native/s1_package/replay.sh" "$work" "$work/logs" 1
cat "$work/logs/audit"

cp "$join/echo.json" "$work/echo.json"
(
    cd "$work"
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run ValidatorBridgeJoinServiceProbe.lean echo.json
) >"$work/lean.rows" 2>&1 || { tail -c 2400 "$work/lean.rows" >&2; exit 1; }
src=$work/source
"$validator" sources "$root" >"$work/before"
mkdir "$src"
cp "$root/Cargo.toml" "$root/Cargo.lock" "$src/"
tar -cf "$work/crates.tar" --exclude .git --exclude target -C "$root" crates
tar -xf "$work/crates.tar" -C "$src"
rm "$work/crates.tar"
tests=$src/crates/makoto-validate/src/validate/tests.rs
cp "$here/validator_service.rs" "$work/observer.rs"
"$validator" join-source "$work/before" "$tests" "$work/observer.rs" >"$work/frozen" || fail 'changed tests'
{ printf '\n'; cat "$work/observer.rs"; } >>"$tests"
snapshot() {
    "$validator" sources "$src" >"$work/current"
    cmp "$work/frozen" "$work/current" || fail 'unexpected validator edits'
    "$validator" sources "$root" >"$work/live"
    cmp "$work/before" "$work/live" || fail 'changed validator or test'
    cmp "$here/validator_service.rs" "$work/observer.rs" || fail 'changed validator or test'
}
snapshot

export CARGO_TARGET_DIR="$work/target"
export MAKOTO_SERVICE_INPUT="$work/echo.json"
export MAKOTO_SERVICE_ROWS="$work/rust.rows"
(
    cd "$src"
    cargo test -q --locked --offline -j2 -p makoto-validate --lib \
        validate::tests::s1_echo_slots -- --exact --nocapture
) >"$work/rust.log" 2>&1 || { tail -c 2400 "$work/rust.log" >&2; exit 1; }
cmp "$work/lean.rows" "$work/rust.rows" || fail 'changed service initialization'
snapshot
mkdir "$work/after"
"$package" collect "$work/roots" "$here" "$work/after" >"$work/after/modules"
cmp "$work/modules" "$work/after/modules" || fail 'changed proof inputs'
while read -r module rel; do
    cmp "$work/after/$rel" "$work/$rel" || fail "changed source $rel"
    if grep -Fqx "$module" "$work/layers" || [ "$module" = ValidatorBridgeJoinServiceProbe ]; then continue; fi
    src=$join
    if [ ! -f "$src/$rel" ]; then src=$checked; fi
    cmp "$src/$rel" "$work/$rel" || fail "changed parent $rel"
done <"$work/modules"
cmp "$join/echo.json" "$work/echo.json" || fail 'changed Echo input'
echo 'Checked all 46 Echo observations for slots 7, 10 and 14, with seven refusal controls.'
