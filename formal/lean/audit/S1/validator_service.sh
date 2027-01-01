#!/bin/sh
# The proof imports both the completed join comparison and the
# checked Echo libraries or service proof. Recheck their source bytes.
set -eu
set -f
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
usage() { echo 'usage: validator_service.sh [--nested] --checked ECHO_OR_SERVICE_AUDIT --join JOIN_AUDIT --work NEW'; }
fail() { echo "$*" >&2; exit 1; }
checked='' join='' work='' nested=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --nested) nested=yes; shift; continue ;;
    esac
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
case "$parent" in "$root/toolchain"|"$root/toolchain/"*|"$root/std"|"$root/std/"*|"$here/observers"|"$here/observers/"*)
    fail 'work inside the validator sources' ;;
esac
mkdir -- "$work"
work=$(CDPATH='' cd -- "$work" && pwd -P)
build() { sh "$here/service_build.sh" "$1" "$work/tools"; }
package=${S1_PACKAGE:-$(build s1_package)}
calls=${S1_CALLS:-$(build s1_calls)}
validator=${S1_VALIDATOR:-$(build s1_validator)}

if [ "$nested" = yes ]; then
    probe=ValidatorBridgeJoinDepthProbe
    printf '%s\n' "$probe" >"$work/roots"
    printf '%s\n' ValidatorBridgeJoinLog ValidatorBridgeJoinDeep ValidatorBridgeJoinDepth \
        ValidatorBridgeJoinOrdered ValidatorBridgeJoinReport ValidatorBridgeJoinOuter >"$work/layers"
    for name in sequenced passed fixed branched inspected projected recorded original service \
        deeper aligned tracked ordered reviewed filtered ordinaryRows serviceRows; do
        echo "Makoto.S1.ValidatorBridge.Flow.Joins.Nested.$name"
    done >"$work/targets"
else
    probe=ValidatorBridgeJoinServiceProbe
    printf '%s\n' "$probe" ValidatorBridgeJoinServiceTransfer >"$work/roots"
    printf '%s\n' ValidatorBridgeJoinService ValidatorBridgeJoinHandles ValidatorBridgeJoinServiceTransfer >"$work/layers"
    for name in complete lock increment wake agreed sampled checked original handoff spawn detach; do
        echo "Makoto.S1.ValidatorBridge.Flow.Joins.Interprocedural.Service.$name"
    done >"$work/targets"
fi
"$package" collect "$work/roots" "$here" "$work" >"$work/modules"
while read -r module rel; do
    if grep -Fqx "$module" "$work/layers" || [ "$module" = "$probe" ]; then continue; fi
    src=$join
    if [ ! -f "$src/$rel" ]; then src=$checked; fi
    cmp "$src/$rel" "$work/$rel" || fail "changed parent $rel"
    obj=${rel%.lean}.olean
    [ -f "$src/$obj" ] || fail "missing checked object $obj"
    ln -s "$src/$obj" "$work/$obj"
done <"$work/modules"
"$calls" theorems "$work/layers" "$work/layers" "$work/targets" >"$work/check.lean"
mkdir "$work/logs"
cp "$work/layers" "$work/check.lean" "$work/logs/"
sh "$root/formal/native/s1_package/replay.sh" "$work" "$work/logs" 1
cat "$work/logs/audit"

names=echo
if [ "$nested" = yes ]; then
    comparison=${S1_COMPARISON:-$(build s1_comparison)}
    "$comparison" packages windows-release >"$work/packages"
    cmp "$join/packages" "$work/packages" || fail 'changed release selection'
    cmp "$join/echo.json" "$checked/echo.json" || fail 'changed service input'
    cp "$join/original-windows" "$work/outer.rows"
    # An audit from before the observer was written in Makoto calls its
    # report rust.rows.
    report=$checked/observed.rows
    if [ ! -f "$report" ]; then report=$checked/rust.rows; fi
    cp "$report" "$work/service.rows"
    names=$(cat "$work/packages")
fi
set --
for name in $names; do
    cp "$join/$name.json" "$work/$name.json"
    set -- "$@" "$name.json"
done
(
    cd "$work"
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    if [ "$nested" = yes ]; then
        set -- --project outer.rows service.rows ordered.rows "$@"
    fi
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$probe.lean" "$@"
) >"$work/lean.rows" 2>&1 || { tail -c 2400 "$work/lean.rows" >&2; exit 1; }
# Build the observer against a copy of the production validator.
compiler=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
src=$work/source
sh "$here/observers/freeze.sh" copy "$root" "$src" toolchain/core toolchain/image toolchain/validate
sh "$src/formal/lean/audit/S1/observers/build.sh" "$compiler" "$work/validator" validator
snapshot() { sh "$here/observers/freeze.sh" check "$root" "$src" || fail 'changed validator or observer'; }
snapshot

observe() { if [ "$nested" = yes ]; then "$work/validator" nested "$work"; else "$work/validator" service "$work/echo.json"; fi; }
observe >"$work/observed.rows" 2>"$work/observed.log" || { tail -c 2400 "$work/observed.log" >&2; exit 1; }
cmp "$work/lean.rows" "$work/observed.rows" || fail 'changed initialization trace'
snapshot
mkdir "$work/after"
"$package" collect "$work/roots" "$here" "$work/after" >"$work/after/modules"
cmp "$work/modules" "$work/after/modules" || fail 'changed proof inputs'
while read -r module rel; do
    cmp "$work/after/$rel" "$work/$rel" || fail "changed source $rel"
    if grep -Fqx "$module" "$work/layers" || [ "$module" = "$probe" ]; then continue; fi
    src=$join
    if [ ! -f "$src/$rel" ]; then src=$checked; fi
    cmp "$src/$rel" "$work/$rel" || fail "changed parent $rel"
done <"$work/modules"
for file in "$@"; do cmp "$join/$file" "$work/$file" || fail 'changed Windows input'; done
if [ "$nested" = yes ]; then
    cmp "$join/packages" "$work/packages" || fail 'changed release selection'
    cmp "$checked/echo.json" "$work/echo.json" || fail 'changed service input'
    cmp "$join/original-windows" "$work/outer.rows" || fail 'changed outer report'
    cmp "$report" "$work/service.rows" || fail 'changed service report'
    echo 'Checked 74 entries, 807 outer exits, 496 nested exits and eight refusal controls.'
else
    echo 'Checked all 46 Echo observations for slots 7, 10 and 14, with seven refusal controls.'
fi
