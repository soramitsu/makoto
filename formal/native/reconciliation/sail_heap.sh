#!/bin/sh
# Only --build runs C code. The model and the compiler must be trusted.
# Snapshots supplied with --run are data, including when checking a link.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: sail_heap.sh --controls [--build DIR] [--gmp DIR] [--run DIR] [--samples N]'
}
build='' run='' gmp=/opt/homebrew/opt/gmp samples=20069980 controls=no
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --controls) controls=yes; shift; continue ;;
    esac
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
    case $1 in
        --build) build=$2 ;;
        --run) run=$2 ;;
        --gmp) gmp=$2 ;;
        --samples) samples=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
if [ "$controls" != yes ]; then usage >&2; exit 2; fi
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
monitor=${HEAP_MONITOR:-$(tool heap_monitor)}
trials=${HEAP_TRIALS:-$(tool heap_trials)}

observe() {
    rc=0
    "$@" >"$case_dir/out" 2>"$case_dir/err" || rc=$?
    printf '%s' "$rc" >"$case_dir/status"
}

if [ -z "$build$run" ]; then
    sources=${HEAP_SOURCES:-$(tool heap_sources)}
    "$monitor" probes >"$work/probes"
    i=0
    while IFS=' ' read -r action value; do
        case_dir=$work/$i
        mkdir "$case_dir"
        case $action in
            vector|model|runtime)
                printf '%s' "$value" >"$case_dir/in"
                observe "$sources" "$action" "$case_dir/in" ;;
            symlink)
                ln -s "$value" "$case_dir/heap.bin"
                observe "$trials" stage "$case_dir" "$case_dir" 2 ;;
            frame)
                : >"$case_dir/empty"
                "$trials" probe "$value" >"$case_dir/words"
                "$trials" sample "${value%% *}" >"$case_dir/sample"
                observe "$monitor" decode "$case_dir/empty" "$case_dir/words" "$case_dir/sample" ;;
            *) exit 1 ;;
        esac
        i=$((i+1))
    done <"$work/probes"
    "$trials" source "$work" >"$work/records"
    "$monitor" source "$work/records"
    exit 0
fi

if [ -n "$build" ]; then
    mode=build
    gmp=$(CDPATH='' cd -P -- "$gmp" && pwd -P)
    for file in sail_heap.h sail_heap.c; do
        cmp -s "$here/$file" "$build/$file" || { echo 'changed heap monitor' >&2; exit 1; }
    done
    (cd -- "$build"
     clang -I "$gmp/include" -I . -DHAVE_SETCONFIG -DMAKOTO_SAIL_TRACE -DMAKOTO_SAIL_CONTINUOUS \
         -O2 -o "$work/probe" "$here/heap_monitor/probe.c" sail_heap.c heap_model.o heap_sail.o \
         heap_rts.o elf.o sail_failure.o -L "$gmp/lib" -lgmp -lz)
    mkdir "$work/cases"
    keys=$("$monitor" keys)
    while [ -n "$keys" ]; do
        key=${keys%"${keys#?}"}
        keys=${keys#?}
        case_dir=$work/cases/$key
        mkdir "$case_dir"
        (cd -- "$case_dir"; observe "$work/probe" "$key")
    done
    "$trials" live "$work/cases" >"$work/records"
    "$monitor" live "$work/records" >"$work/live"
fi

if [ -n "$run" ]; then
    mode=run
    "$trials" stage "$run" "$work" "$samples" >/dev/null
    "$monitor" decode "$work/data" "$work/counts" "$work/sample" >/dev/null
    "$monitor" wire "$work/data" "$work/counts" >"$work/plan"
    "$trials" edits "$work" "$work/plan" >"$work/edits"
    : >"$work/verdicts"
    while read -r data counts; do
        rc=0
        "$monitor" decode "$work/$data" "$work/$counts" "$work/sample" >"$work/out" 2>"$work/err" || rc=$?
        case $rc in
            0) printf '\0' >>"$work/verdicts" ;;
            1) test ! -s "$work/out" && test -s "$work/err" || exit 1
               printf '\1' >>"$work/verdicts" ;;
            *) cat "$work/err" >&2; exit 1 ;;
        esac
    done <"$work/edits"
    "$monitor" verify "$work/data" "$work/counts" "$work/verdicts" >"$work/wire"
    if [ -n "$build" ]; then
        mode=both
        sources=${HEAP_SOURCES:-$(tool heap_sources)}
        links=${HEAP_LINKS:-$(tool heap_links)}
        storage=${MODEL_STORAGE:-$(tool model_storage)}
        "$sources" header "$build/armv9.c" >"$work/roots"
        "$links" "$work/roots" "$build/heap_model.o" "$build/sail-steps" \
            "$work/ranges" "$work/header" >"$work/addresses"
        "$storage" ranges "$work/ranges" >/dev/null
        "$monitor" image "$work/header" "$work/addresses" "$work/data" >"$work/image"
    fi
fi
"$trials" report "$work" "$mode"
