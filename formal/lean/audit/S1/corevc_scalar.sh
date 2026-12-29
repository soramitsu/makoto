#!/bin/sh
# Replay the checked scalar packet and its successive extensions.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
pkg=$(CDPATH='' cd -- "$here/../../../native/s1_scalar" && pwd)
fail() { echo "$*" >&2; exit 2; }
usage() {
    echo 'Usage: sh corevc_scalar.sh verified|automatic|published|identity --bundle PATH'
    echo '       [--jobs 1..8] [--report NEW | --check-report FILE] [--tree DIRECTORY]'
}
case "${1:-}" in
    verified|automatic|published|identity) through=$1; shift;;
    -h|--help) usage; exit 0;;
    *) usage >&2; exit 2;;
esac
bundle='' report='' check='' tree='' jobs=2
while [ "$#" -gt 0 ]; do
    case "$1" in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --bundle) bundle=$2;;
        --report) report=$2;;
        --check-report) check=$2;;
        --jobs) jobs=$2;;
        --tree) tree=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
[ -n "$bundle" ] || fail '--bundle is required'
[ -z "$report" ] || [ -z "$check" ] || fail 'choose a new report or an existing report'
case "$jobs" in [1-8]) ;; *) fail 'expected 1 to 8 jobs';; esac
bundle=$(CDPATH='' cd -- "$bundle" && pwd -P)
job=$(mktemp -d)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
job=$(CDPATH='' cd -- "$job" && pwd -P)
if [ -z "$tree" ]; then tree=$job/tree; fi
mkdir -p "$tree"
tree=$(CDPATH='' cd -- "$tree" && pwd -P)
build() { sh "$here/service_build.sh" "$1" "$job"; }
if [ -z "${S1_ARCHIVE:-}" ]; then S1_ARCHIVE=$(build s1_archive); fi
if [ -z "${S1_RENDER_DRIVER:-}" ]; then
    mkdir "$job/render"
    sh "$here/render/build.sh" "$job/render"
    S1_RENDER_DRIVER=$job/render/target/debug/s1_render
fi
export S1_ARCHIVE S1_RENDER_DRIVER
action=check
set -- --jobs "$jobs"
if [ -n "$check" ]; then action=stage; set -- --inventory; fi
sh "$here/corevc_archive.sh" --tree "$tree" --bundle "$bundle" --report "$tree/archive.json" "$@"
if [ -z "${S1_SCALAR:-}" ]; then S1_SCALAR=$(build s1_scalar); fi
if [ -z "${RECEIPT_IDENTITY:-}" ]; then RECEIPT_IDENTITY=$(build receipt_identity); fi
if [ -z "${SCALAR_SOURCES:-}" ]; then SCALAR_SOURCES=$(build scalar_sources); fi
if [ -z "${KERNEL_CASES:-}" ]; then KERNEL_CASES=$(build kernel_cases); fi
export S1_SCALAR RECEIPT_IDENTITY SCALAR_SOURCES KERNEL_CASES
for table in minimum distance loop rec; do
    sh "$pkg/generate.sh" "$bundle" "$table" "$through" "$job/$table"
done
cold=$bundle/cold/direct.json
prior=$tree/archive.json
reverse=''
for step in verified automatic published identity; do
    sh "$pkg/phase.sh" "$step" "$tree" "$job" "$jobs" "$action"
    if [ "$action" = check ]; then
        "$S1_SCALAR" append "$step" "$tree" "$prior" "$cold" >"$job/$step.json"
        prior=$job/$step.json
    fi
    reverse="$step $reverse"
    if [ "$step" = "$through" ]; then break; fi
done
if [ "$action" = stage ]; then
    prior=$check
    for step in $reverse; do
        "$S1_SCALAR" validate "$step" "$tree" "$prior" "$cold" >"$job/$step.parent"
        prior=$job/$step.parent
    done
    echo "Checked all four scalar tables through $through against the archived sources and reports without Lean."
else
    if [ -n "$report" ]; then "$S1_ARCHIVE" publish "$prior" "$report"; fi
    echo "Checked all four scalar tables through $through from Core and direct evidence bytes."
fi
