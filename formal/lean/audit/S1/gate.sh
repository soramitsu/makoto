#!/bin/sh
# Replay Gate's two bounds against the exact checked statements.
set -eu
usage() {
    echo 'Usage: sh gate.sh --inputs DIR --gate gate.zip --work NEW_DIR'
}
inputs='' gate='' work=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0;;
        --inputs) inputs=$2;;
        --gate) gate=$2;;
        --work) work=$2;;
        *) usage >&2; exit 2;;
    esac
    shift 2
done
if [ -z "$inputs" ] || [ -z "$gate" ] || [ -z "$work" ]; then usage >&2; exit 2; fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
native=$root/formal/native
assets=$native/s1_goals
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
goals=${S1_GOALS:-}
contracts=${S1_CONTRACTS:-}
if [ -z "$goals" ]; then goals=$(sh "$here/service_build.sh" s1_goals "$tmp"); fi
if [ -z "$contracts" ]; then contracts=$(sh "$here/service_build.sh" s1_contracts "$tmp"); fi
cp "$inputs/gate.json" "$inputs/gate.ukehi" "$tmp/"
cp "$gate" "$tmp/gate.zip"
"$contracts" member "$tmp/gate.zip" gate.ofuda >"$tmp/ofuda"
bind() {
    "$goals" --draw-controls "$tmp/gate.json" "$tmp/gate.ukehi" "$tmp/ofuda" \
        "$1/Makoto/Prelude.lean" "$2/GateReleased.lean"
}
bind "$root/formal/lean" "$here" >"$tmp/before"
mkdir -p "$(dirname "$work")"
mkdir "$work"
work=$(CDPATH='' cd -- "$work" && pwd)
mkdir "$work/lean"
sh "$native/raw_runs/replay.sh" draw "$root" "$assets" "$work" 2 ''
bind "$work/lean" "$work/lean" >"$tmp/checked"
cmp "$tmp/before" "$tmp/checked"
for src in "$work"/lean/*.lean "$work"/lean/Makoto/*.lean; do
    case $src in
        */Makoto/*) actual=$root/formal/lean/Makoto;;
        *) actual=$here;;
    esac
    cmp "$src" "$actual/${src##*/}"
done
cmp "$inputs/gate.json" "$tmp/gate.json"
cmp "$inputs/gate.ukehi" "$tmp/gate.ukehi"
cmp "$gate" "$tmp/gate.zip"
printf '%s' '["main::draw#s6.bounds.1","main::draw#s13.bounds.1"]' >"$work/ids.json"
cat "$tmp/checked"
