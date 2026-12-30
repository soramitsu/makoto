#!/bin/sh
# Inspect authenticated Darwin model images as data. No disassembly,
# execution or debug information is required.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: sh vector_storage.sh --model SNAPSHOT --object OBJECT --support REPORT --link IMAGE [--link IMAGE]"
    echo "       sh vector_storage.sh --controls [--object OBJECT --support REPORT --link IMAGE]"
}
bad() { usage >&2; exit 2; }
invalid() { echo "$*" >&2; exit 1; }
controls=no excess=no model='' object='' support='' first='' second=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --controls) controls=yes; shift; continue ;;
        --help|-h) usage; exit 0 ;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || bad
    case "$1" in
        --model) model=$2 ;;
        --object) object=$2 ;;
        --support) support=$2 ;;
        --link)
            if [ -z "$first" ]; then first=$2
            elif [ -z "$second" ]; then second=$2
            else excess=yes
            fi ;;
        *) bad ;;
    esac
    shift 2
done
if [ "$controls" = yes ]; then
    [ -z "$model" ] || invalid 'model is not a control input'
    [ -z "$second" ] || invalid 'expected object, link and support'
    if [ -n "$object$support$first" ]; then
        [ -n "$object" ] && [ -n "$support" ] && [ -n "$first" ] || invalid 'expected object, link and support'
    fi
else
    [ -n "$model" ] && [ -n "$object" ] && [ -n "$support" ] && [ -n "$first" ] || bad
fi
[ "$excess" = no ] || invalid 'expected one or both pinned executables'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
storage=${MODEL_STORAGE:-$(tool model_storage)}
reject() {
    rc=0
    "$storage" "$@" >"$work/out" 2>"$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ] || [ ! -s "$work/err" ]; then
        echo "unexpected storage control result for $1" >&2
        exit 1
    fi
    cat "$work/err"
}
if [ "$controls" = yes ]; then
    printf changed >"$work/input"
    for group in 0 1 2 3; do reject pin "$work/input" "$group"; done >"$work/pins"
    "$storage" pin-log "$work/pins" >"$work/verified"
    if [ -z "$object" ]; then cat "$work/verified"; exit 0; fi
    for trial in 1 2 3 4 5; do
        reject perturb "$object" "$first" "$support" "$trial"
    done >"$work/changes"
    "$storage" link-log "$object" "$first" "$support" "$work/changes"
else
    encoding=$("$storage" source "$model" "$work/input")
    case "$encoding" in
        gzip) gzip -dc <"$work/input" >"$work/model" ;;
        raw) mv "$work/input" "$work/model" ;;
        *) exit 1 ;;
    esac
    sources=${HEAP_SOURCES:-$(tool heap_sources)}
    "$sources" header "$work/model" >"$work/header"
    if [ -n "$second" ]; then
        "$storage" both "$support" "$work/header" "$object" "$first" "$second"
    else
        "$storage" audit "$support" "$work/header" "$object" "$first"
    fi
fi
