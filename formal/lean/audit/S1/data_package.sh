#!/bin/sh
# Replay package correctness in a new proof tree. Optional Windows inputs
# select the literal, archive and executable package comparisons.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
pkg=$root/formal/native/s1_package
usage() {
    echo 'Usage: sh data_package.sh --work NEW [--jobs 1..8] [--escape CORE]'
    echo '       [--octet ZIP] [--transfer ZIP --core CORE]'
}
fail() { echo "$*" >&2; exit 2; }
work='' jobs=2 octet='' transfer='' core='' escape=''
while [ "$#" -gt 0 ]; do
    case "$1" in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --work) work=$2;;
        --jobs) jobs=$2;;
        --octet) octet=$2;;
        --escape) escape=$2;;
        --transfer) transfer=$2;;
        --core) core=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
[ -n "$work" ] || fail '--work is required'
case "$jobs" in [1-8]) ;; *) fail 'expected 1 to 8 jobs';; esac
if { [ -n "$transfer" ] && [ -z "$core" ]; } || { [ -z "$transfer" ] && [ -n "$core" ]; }; then
    fail '--transfer and --core must be supplied together'
fi
mkdir "$work"
tree=$(CDPATH='' cd -- "$work" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd -P)
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(sh "$here/service_build.sh" s1_calls "$tmp"); fi
if [ -z "${S1_PACKAGE:-}" ]; then S1_PACKAGE=$(sh "$here/service_build.sh" s1_package "$tmp"); fi
export S1_CALLS
if [ -n "$octet$transfer" ] && [ -z "${S1_CONTRACTS:-}" ]; then
    S1_CONTRACTS=$(sh "$here/service_build.sh" s1_contracts "$tmp")
    export S1_CONTRACTS
fi
if [ -n "$octet$escape$transfer" ] && [ -z "${S1_SERVICE_DRIVER:-}" ]; then
    mkdir "$tmp/service"
    sh "$here/service/build.sh" "$tmp/service"
    S1_SERVICE_DRIVER=$tmp/service/target/debug/s1_service
    export S1_SERVICE_DRIVER
fi
sh "$pkg/sources.sh" >"$tmp/sources"
"$S1_PACKAGE" stage "$tmp/sources" "$tree" >"$tmp/layers"
"$S1_CALLS" theorems "$pkg/roots" "$pkg/modules" "$pkg/targets" >"$tmp/check.lean"
: >"$tmp/escape"
printf null >"$tmp/octet"
printf null >"$tmp/transfer"
if [ -n "$escape" ]; then
    "$S1_SERVICE_DRIVER" reader "$escape" "$tree/EscapeComplete.lean" >"$tmp/escape"
fi
if [ -n "$octet" ]; then
    sh "$here/service/package.sh" octet "$octet" "$tree/OctetData.lean" "$tree/OctetEvidence.lean" >"$tmp/octet"
fi
sh "$pkg/replay.sh" "$tree" "$tmp" "$jobs"
if [ -n "$transfer" ]; then
    sh "$here/service/package.sh" transfer "$transfer" "$core" "$tree/transfer" >"$tmp/transfer"
    cp "$here/DataPackageFilesVM.lean" "$tree/"
    (
        cd "$tree"
        ulimit -s "$(ulimit -H -s)"
        LEAN_PATH="$tree" LEAN_NUM_THREADS=1 lean -j1 -s131072 -M6800 -DwarningAsError=true \
            --run DataPackageFilesVM.lean "$tree/transfer" >"$tmp/transfer-run" 2>&1
    ) || { tail -c 3500 "$tmp/transfer-run" >&2; exit 1; }
    cmp "$here/DataPackageFilesVM.lean" "$tree/DataPackageFilesVM.lean"
fi
sh "$pkg/sources.sh" >"$tmp/after"
cmp "$tmp/sources" "$tmp/after"
"$S1_PACKAGE" report "$tmp/sources" "$tree" "$tmp" >"$tmp/report"
cp "$tmp/report" "$tree/report.json"
printf 'Replayed %s modules with leanchecker. ' "$(awk '{ n += NF } END {print n}' "$tmp/layers")"
cat "$tmp/audit"
