#!/bin/sh
# Check the original packet or rerun the independent Rust and Lean observers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
assets=$root/formal/native/cooperative
fail() { echo "$*" >&2; exit 1; }
usage() {
    echo 'Usage: cooperative_tasks.sh [--sources ROOT] (--archive DIR [--repair ROOT] | --out NEW --lean-bin BIN [--snapshot DIR])'
}
archive='' out='' lean='' snapshot='' source='' repair=''
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case $2 in /*) value=$2;; *) value=$PWD/$2;; esac
    case $1 in
        --archive) [ -z "$archive" ] || fail 'duplicate archive'; archive=$value;;
        --out) [ -z "$out" ] || fail 'duplicate output'; out=$value;;
        --snapshot) snapshot=$value;;
        --lean-bin) lean=$value;;
        --sources) source=$value;;
        --repair) repair=$value;;
        *) fail "unknown argument $1";;
    esac
    shift 2
done
if [ -n "$archive" ]; then
    [ -z "$out$snapshot" ] || fail '--archive includes its interpreter'
    tmp=$(mktemp -d)
else
    [ -n "$out" ] && [ -n "$lean" ] && [ -z "$repair" ] || { usage >&2; exit 1; }
    [ ! -e "$out" ] && [ ! -L "$out" ] || fail 'expected new output directory'
    tmp=$(mktemp -d "$(dirname "$out")/.cooperative.XXXXXXXX")
fi
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "$source" ]; then
    # The archived measurement covers a historical Rust workspace, its
    # standard library, and the historical driver as inert source bytes.
    source=$tmp/prior
    mkdir "$source"
    git -C "$root" archive 75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f \
        Cargo.toml Cargo.lock crates examples/learn-fold std formal/lean/audit/S1 \
        formal/lean/audit/NativeProof/CoreJson.lean formal/native/windows/CoreBytes.lean >"$tmp/source.tar"
    tar -xf "$tmp/source.tar" -C "$source"
fi
if [ -n "${S1_COOPERATIVE:-}" ]; then
    case $S1_COOPERATIVE in /*) bin=$S1_COOPERATIVE;; *) bin=$PWD/$S1_COOPERATIVE;; esac
else
    cp -R "$assets/Kamotsu.toml" "$assets/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/cooperative
fi
stage=$tmp/work
if [ -n "$repair" ]; then
    "$bin" repair "$source" "$assets" "$archive" "$stage" "$repair"
    (cd "$stage/rust" && sh "$assets/observe.sh" "$source")
    "$bin" compare "$source" "$assets" "$archive" "$stage" "$repair"
elif [ -n "$archive" ]; then
    "$bin" archive "$source" "$assets" "$archive"
else
    snapshot=${snapshot:--}
    "$bin" stage "$source" "$assets" "$snapshot" "$stage"
    (cd "$stage/rust" && sh "$assets/observe.sh" "$source")
    cp "$stage/rust/tasks.json" "$stage/proof/"
    cp "$stage/rust/tasks.json" "$stage/packet/"
    cp "$stage/rust/observed" "$stage/packet/rust.txt"
    (cd "$stage/proof" && sh "$assets/replay.sh" "$lean")
    "$bin" finish "$source" "$assets" "$snapshot" "$stage"
    "$bin" archive "$source" "$assets" "$stage/packet" >/dev/null
    [ ! -e "$out" ] && [ ! -L "$out" ] || fail 'output directory appeared during replay'
    mv "$stage/packet" "$out"
fi
