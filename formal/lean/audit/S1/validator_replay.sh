#!/bin/sh
# Replay the selected observations and the complete ordered report against Core.
# The prior nested audit supplies both the data and the checked library.
set -eu
set -f
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
usage() { echo 'usage: validator_replay.sh --checked NESTED_AUDIT --work NEW'; }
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
[ -n "$checked" ] && [ -n "$work" ] || { usage >&2; exit 2; }
checked=$(CDPATH='' cd -- "$checked" && pwd -P)
mkdir -- "$work"
work=$(CDPATH='' cd -- "$work" && pwd -P)
build() { sh "$here/service_build.sh" "$1" "$work/tools"; }
package=${S1_PACKAGE:-$(build s1_package)}
calls=${S1_CALLS:-$(build s1_calls)}
comparison=${S1_COMPARISON:-$(build s1_comparison)}
probe=ValidatorBridgeReplayProbe
full=ValidatorBridgeReplayFullProbe
printf '%s\n' "$probe" "$full" >"$work/roots"
printf '%s\n' ValidatorBridgeReplay ValidatorBridgeReplaySource \
    ValidatorBridgeReplayLift ValidatorBridgeReplayMax ValidatorBridgeReplaySelect \
    ValidatorBridgeReplayFull >"$work/layers"
for name in passed indexed inspected accepted restored source allBodies \
    Widen.direct Widen.marks Widen.walk Widen.review Widen.frame \
    Maximum.distinct Maximum.smaller Maximum.stable Maximum.greatest Maximum.included Maximum.possible \
    Automatic.listed Automatic.recover Automatic.covers Automatic.available \
    Automatic.position Automatic.splitFrames Automatic.restored Automatic.source Automatic.complete; do
    echo "Makoto.S1.ValidatorBridge.Flow.Joins.Replay.$name"
done >"$work/targets"
"$package" collect "$work/roots" "$here" "$work" >"$work/modules"
added() { [ "$1" = "$probe" ] || [ "$1" = "$full" ] || grep -Fqx "$1" "$work/layers"; }
while read -r module rel; do
    if added "$module"; then continue; fi
    cmp "$checked/$rel" "$work/$rel" || fail "changed parent $rel"
    obj=${rel%.lean}.olean
    [ -f "$checked/$obj" ] || fail "missing checked object $obj"
    ln -s "$checked/$obj" "$work/$obj"
done <"$work/modules"
"$calls" theorems "$work/layers" "$work/layers" "$work/targets" >"$work/check.lean"
mkdir "$work/logs"
cp "$work/layers" "$work/check.lean" "$work/logs/"
sh "$root/formal/native/s1_package/replay.sh" "$work" "$work/logs" 1
cat "$work/logs/audit"

"$comparison" packages windows-release >"$work/packages"
cmp "$checked/packages" "$work/packages" || fail 'changed release selection'
cp "$checked/ordered.rows" "$work/ordered.rows"
set --
for name in $(cat "$work/packages"); do
    cp "$checked/$name.json" "$work/$name.json"
    set -- "$@" "$name.json"
done
(
    cd "$work"
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$probe.lean" ordered.rows "$@"
    lean -j1 -s131072 -M6800 -DwarningAsError=true --run "$full.lean" ordered.rows "$@"
) >"$work/results" 2>&1 || { tail -c 2400 "$work/results" >&2; exit 1; }

mkdir "$work/after"
"$package" collect "$work/roots" "$here" "$work/after" >"$work/after/modules"
cmp "$work/modules" "$work/after/modules" || fail 'changed proof inputs'
while read -r module rel; do
    cmp "$work/after/$rel" "$work/$rel" || fail "changed source $rel"
    if ! added "$module"; then
        cmp "$checked/$rel" "$work/$rel" || fail "changed parent $rel"
    fi
done <"$work/modules"
for file in packages ordered.rows "$@"; do
    cmp "$checked/$file" "$work/$file" || fail "changed input $file"
done
cat "$work/results"
