#!/bin/sh
# Check a recorded packet, or run the Makoto observer and Lean again.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
assets=$root/formal/native/cooperative
fail() { echo "$*" >&2; exit 1; }
usage() { echo 'Usage: cooperative_tasks.sh --archive DIR | --out NEW --lean-bin BIN'; }
archive='' out='' lean=''
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case $2 in /*) value=$2;; *) value=$PWD/$2;; esac
    case $1 in
        --archive) [ -z "$archive" ] || fail 'duplicate archive'; archive=$value;;
        --out) [ -z "$out" ] || fail 'duplicate output'; out=$value;;
        --lean-bin) lean=$value;;
        *) fail "unknown argument $1";;
    esac
    shift 2
done
if [ -n "$archive" ]; then
    [ -z "$out$lean" ] || { usage >&2; exit 1; }
    tmp=$(mktemp -d)
else
    [ -n "$out" ] && [ -n "$lean" ] || { usage >&2; exit 1; }
    [ ! -e "$out" ] && [ ! -L "$out" ] || fail 'expected new output directory'
    tmp=$(mktemp -d "$(dirname "$out")/.cooperative.XXXXXXXX")
fi
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -n "${S1_COOPERATIVE:-}" ]; then
    case $S1_COOPERATIVE in /*) bin=$S1_COOPERATIVE;; *) bin=$PWD/$S1_COOPERATIVE;; esac
else
    cp -R "$assets/Kamotsu.toml" "$assets/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/cooperative
fi
if [ -n "$archive" ]; then
    "$bin" archive "$root" "$archive"
    exit
fi
stage=$tmp/work
"$bin" stage "$root" "$stage"
sh "$assets/observe.sh" "$stage/run"
mkdir "$stage/packet"
cp "$stage/run/tasks.json" "$stage/proof/"
cp "$stage/run/tasks.json" "$stage/packet/"
cp "$stage/run/observed" "$stage/packet/makoto.txt"
# leanchecker looks for lean on the search path.
(cd "$stage/proof" && PATH="$lean:$PATH" sh "$assets/replay.sh" "$lean")
"$bin" finish "$root" "$stage"
"$bin" archive "$root" "$stage/packet" >/dev/null
[ ! -e "$out" ] && [ ! -L "$out" ] || fail 'output directory appeared during replay'
mv "$stage/packet" "$out"
