#!/bin/sh
# Replay only the source bytes authenticated by trajectory_checks. All
# compiler outputs, including imported oleans, originate in this run.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: trajectory.sh --bundle FILE [--handlers] [--lean-bin DIR --jobs 1..20 | --sources-only]'
    echo '                     [--base RETAIL --measure IMAGE --run CAPTURE]'
    echo '       trajectory.sh --controls'
}
invalid() { usage >&2; exit 2; }
kind=base jobs=1 controls=no replay=yes base='' image='' run='' bundle='' tools=''
if test "$#" -eq 1 && test "$1" = --controls; then controls=yes; shift; fi
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --handlers) kind=direct; shift; continue ;;
        --sources-only) replay=no; shift; continue ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; opt=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    if test "$opt" = --jobs; then
        case $value in [1-9]|1[0-9]|20) jobs=$value; continue ;; *) invalid ;; esac
    fi
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $opt in
        --bundle) bundle=$value ;;
        --lean-bin) tools=$value ;;
        --base) base=$value ;;
        --measure) image=$value ;;
        --run) run=$value ;;
        *) invalid ;;
    esac
done
if test "$controls" = no; then
    test -n "$bundle" || invalid
    if test -n "$base$image$run"; then
        test -n "$base" && test -n "$image" && test -n "$run" ||
            { echo 'export requires --base, --measure and --run' >&2; exit 2; }
    fi
    test "$replay" = no || test -n "$tools" ||
        { echo '--lean-bin is required for proof replay' >&2; exit 2; }
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
check=${TRAJECTORY_CHECKS:-$(tool trajectory_checks)}
closure() {
    "$dispatch" closure "$1" "$2" >"$3" ||
        { echo "missing trajectory module in $1" >&2; return 1; }
}
extend() {
    "$carry" handlers "$here" >"$work/handlers"
    "$check" extend "$work/raw" "$work/handlers" >"$work/all"
    closure SailDirect "$work/all" "$work/reachable"
    "$carry" closure "$work/all" "$work/reachable" "$work/reachable" >"$work/files"
}
checkpoints() {
    pin=$1 folder=$2
    set --
    n=0
    while test "$n" -lt 33; do
        set -- "$@" "$folder/$n/out"
        n=$((n+1))
    done
    "$check" checkpoints "$pin" "$@"
}
if test "$controls" = yes; then
    carry=${CARRY_AUDIT:-$(tool carry_audit)}
    dispatch=${DISPATCH_TABLES:-$(tool dispatch_tables)}
    # shellcheck source=trajectory_checks/controls.sh
    . "$here/trajectory_checks/controls.sh"
    exit 0
fi

if test -n "$base"; then
    kernel=${KERNEL_BUNDLE:-$(tool kernel_bundle)}
    "$kernel" base "$base" >"$work/retail"
    "$check" image "$image" >"$work/image"
    vector=${VECTOR_CHECKS:-$(tool vector_checks)}
    "$vector" canonical "$work/image" >/dev/null
    trials=${VECTOR_TRIALS:-$(tool vector_trials)}
    packets=${SAIL_PACKETS:-$(tool sail_packets)}
    "$trials" retail >"$work/wire"
    "$check" layout "$work/image" >"$work/layout"
    "$packets" boot "$work/layout" >"$work/prefix"
    "$check" boot "$work/image" "$work/prefix" "$work/wire" >"$work/request"
    "$check" request "$work/request" >"$work/boot"
    "$check" stream "$run/instructions.bin" >"$work/stream"
    checkpoints 1ea83db269bd3b432f62a959186026169412af54f9fa26992fd7904bc9023ac0 "$run" >"$work/states"

    blocks=${TRAJECTORY_BLOCKS:-$(tool trajectory_blocks)}
    pages=${TRAJECTORY_PAGES:-$(tool trajectory_pages)}
    joins=${TRAJECTORY_SOURCES:-$(tool trajectory_sources)}
    "$blocks" blocks "$work/boot" >"$work/blocks"
    "$pages" pages "$work/boot" "$work/stream" "$work/states" >"$work/pages"
    templates=$here/trajectory_sources
    "$joins" joins "$work/boot" "$templates/Section.lean.in" "$templates/Call.lean.in" \
        "$templates/Closed.lean.in" >"$work/joins"
    "$check" local "$here" >"$work/extra"
    for group in blocks pages joins; do
        "$check" proposals "$work/$group" >"$work/proposed"
        "$check" merge "$work/extra" "$work/proposed" >"$work/merged"
        mv "$work/merged" "$work/extra"
    done
    "$check" base "$work/retail" "$work/extra" >"$work/combined"
    dispatch=${DISPATCH_TABLES:-$(tool dispatch_tables)}
    closure TrajectoryLoaded "$work/combined" "$work/names"
    "$check" select "$work/combined" "$work/names" "$work/extra" >"$work/export"
    "$check" bundle "$work/export" >"$work/raw"
else
    "$check" bundle "$bundle" >"$work/raw"
fi

carry=${CARRY_AUDIT:-$(tool carry_audit)}
files=$work/raw
if test "$kind" = direct; then
    dispatch=${dispatch:-${DISPATCH_TABLES:-$(tool dispatch_tables)}}
    extend
    files=$work/files
    echo 'Authenticated 12 additional handler modules. SHA-256 3f4129273d6f5b931a43ed3116a10109eb9d770be325fc93d3abe749be0b2d62'
fi
if test -n "$base"; then "$check" publish "$work/raw" "$bundle" >/dev/null; fi
count=$("$carry" count "$files")
echo "Authenticated source bundle 53bc0bbda61489ad920295506c85890337d2f6d35ea421e3bba108f8d166c08b. Total modules: $count"
if test "$replay" = no; then
    echo 'Skipped proof replay (--sources-only).'
    exit 0
fi
"$tools/lean" --version >"$work/version"
"$carry" version "$work" >/dev/null || { echo 'requires Lean 4.30.0' >&2; exit 1; }
kernel=${kernel:-${KERNEL_BUNDLE:-$(tool kernel_bundle)}}
mkdir "$work/proof"
"$kernel" plan "$files" "$work/proof" >"$work/proof/plan"
sh "$here/kernel_bundle/collect.sh" "$work/proof" "$tools" "$jobs" 262144 "$count"
"$carry" reports "$work/proof" "$files" "$work/proof/complete" >"$work/logs"
"$check" verify "$kind" "$work/logs" >/dev/null
echo 'Kernel and leanchecker verified all 20,069,979 steps and the checked Core publication.'
if test "$kind" = direct; then
    echo 'Verified projected handlers at all 971 sites and byte confinement for loads and stores.'
fi
