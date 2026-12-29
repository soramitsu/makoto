#!/bin/sh
# Prove the pinned transfer release against the checked DataExampleFiles tree.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
pkg=$root/formal/native/s1_transfer
package=$root/formal/native/s1_package
usage() {
    echo 'Usage: sh transfer_kernel.sh --work NEW --checked PACKAGE --transfer ZIP --core CORE'
    echo '       [--reuse TRUSTED_TRANSFER] [--jobs 1..8]'
    echo 'Run data_package.sh first. Allow 15 GB per concurrent kernel reduction.'
}
fail() { echo "$*" >&2; exit 2; }
work='' checked='' transfer='' core='' reuse='' jobs=2
while [ "$#" -gt 0 ]; do
    case "$1" in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --work) work=$2;;
        --checked) checked=$2;;
        --transfer) transfer=$2;;
        --core) core=$2;;
        --reuse) reuse=$2;;
        --jobs) jobs=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
[ -n "$work" ] && [ -n "$checked" ] && [ -n "$transfer" ] && [ -n "$core" ] ||
    fail '--work, --checked, --transfer and --core are required'
case "$jobs" in [1-8]) ;; *) fail 'expected 1 to 8 jobs';; esac
mkdir "$work"
tree=$(CDPATH='' cd -- "$work" && pwd -P)
checked=$(CDPATH='' cd -- "$checked" && pwd -P)
if [ -n "$reuse" ] && [ -d "$reuse" ]; then
    reuse=$(CDPATH='' cd -- "$reuse" && pwd -P)
else
    reuse=''
fi
job=$(mktemp -d)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
job=$(CDPATH='' cd -- "$job" && pwd -P)
build() { sh "$here/service_build.sh" "$1" "$job"; }
if [ -z "${S1_TRANSFER:-}" ]; then S1_TRANSFER=$(build s1_transfer); fi
"$S1_TRANSFER" pin "$core"
sh "$here/service/package.sh" transfer "$transfer" "$core" "$tree/transfer" >"$job/release"
cmp "$core" "$tree/transfer/core.json"
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(build s1_calls); fi
if [ -z "${S1_PACKAGE:-}" ]; then S1_PACKAGE=$(build s1_package); fi
export S1_CALLS
parents() { sh "$package/sources.sh" --roots DataExampleFiles; }
parents >"$job/parents"
"$S1_PACKAGE" stage "$job/parents" "$tree" >"$job/base"
while IFS= read -r layer; do
    for name in $layer; do
        file=$(printf %s "$name" | tr . /)
        cmp "$tree/$file.lean" "$checked/$file.lean"
        [ -f "$checked/$file.olean" ] || fail "missing checked object $name"
        ln -s "$checked/$file.olean" "$tree/$file.olean"
    done
done <"$job/base"
cp "$here/TransferProbe.lean" "$tree/"
(
    cd "$tree"
    ulimit -s "$(ulimit -H -s)"
    LEAN_PATH="$tree" LEAN_NUM_THREADS=1 lean -j1 -s131072 -M6800 -DwarningAsError=true \
        --run TransferProbe.lean transfer >"$job/proposals" 2>&1
) || { tail -c 900 "$job/proposals" >&2; exit 1; }
"$S1_TRANSFER" generate "$tree/transfer" "$pkg/templates" "$here/TransferKernel.lean" "$job" >"$job/sources"
mkdir "$job/staged"
"$S1_PACKAGE" stage "$job/sources" "$job/staged" >"$job/all"
# A mismatched parent in the old transfer tree invalidates all its children,
# even when the new --checked tree supplied a current parent object.
echo TransferComplete >"$job/changed"
while IFS= read -r layer; do
    for name in $layer; do
        file=$(printf %s "$name" | tr . /)
        case "$name" in
            Transfer*) cp "$job/staged/$file.lean" "$tree/$file.lean";;
            *) cmp "$job/staged/$file.lean" "$tree/$file.lean";;
        esac
        if [ -n "$reuse" ] && { [ ! -f "$reuse/$file.olean" ] ||
            [ ! -f "$reuse/$file.lean" ] || ! cmp -s "$tree/$file.lean" "$reuse/$file.lean"; }; then
            echo "$name" >>"$job/changed"
        fi
    done
done <"$job/all"
"$S1_PACKAGE" affected "$job/sources" "$job/changed" >"$job/affected"
while IFS= read -r layer; do
    for name in $layer; do
        case "$name" in Transfer*) ;; *) continue;; esac
        if [ -z "$reuse" ] || grep -Fqx "$name" "$job/affected"; then
            printf '%s ' "$name"
        else
            ln -s "$reuse/$name.olean" "$tree/$name.olean"
            echo 'previously checked' >"$job/$name.log"
        fi
    done
    printf '\n'
done <"$job/all" >"$job/layers"
"$S1_CALLS" theorems "$pkg/roots" "$job/modules" "$pkg/targets" >"$job/check.lean"
sh "$package/replay.sh" "$tree" "$job" "$jobs" --transfer
parents >"$job/after"
cmp "$job/parents" "$job/after"
cmp "$here/TransferProbe.lean" "$tree/TransferProbe.lean"
"$S1_PACKAGE" audit "$job/sources" "$tree" "$job" Transfer >"$job/verified"
"$S1_TRANSFER" report "$tree" "$job" >"$job/report"
cp "$job/report" "$tree/report.json"
echo "$(cat "$job/audit") Verified all five function bodies, 20 direct receipts and four scalar examples."
