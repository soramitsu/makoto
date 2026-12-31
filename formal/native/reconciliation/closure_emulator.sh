#!/bin/sh
# Authenticate one snapshot per measurement, then observe each complete
# closure execution in Unicorn. The handler itself never runs.
set -eu
usage() {
    echo 'usage: closure_emulator.sh (--evidence DIR [--build leading|collected]... | --image FILE [--kind chain]) [--mutations] [--unicorn-sdk DIR]'
}
invalid() { usage >&2; exit 2; }
sdk=${UNICORN_SDK:-} root='' image='' kind='' changes=0 leading=0 collected=0
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --mutations) changes=1; shift; continue ;;
        --*=*) flag=${1%%=*} value=${1#*=}; shift ;;
        --*) [ "$#" -ge 2 ] || invalid
            case $2 in -*) invalid ;; esac
            flag=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    [ -n "$value" ] || invalid
    case $flag in
        --build)
            case $value in leading) leading=1 ;; collected) collected=1 ;; *) invalid ;; esac
            continue ;;
        --kind) [ "$value" = chain ] || invalid; kind=chain; continue ;;
    esac
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $flag in --evidence) root=$value ;; --image) image=$value ;; --unicorn-sdk) sdk=$value ;; *) invalid ;; esac
done
if [ -n "$image" ]; then
    [ -z "$root" ] && [ "$leading$collected" = 00 ] || invalid
else
    [ -n "$root" ] && [ -z "$kind" ] || invalid
    if [ "$leading$collected" = 00 ]; then leading=1 collected=1; fi
fi
if [ -z "$sdk" ] && [ -n "${VIRTUAL_ENV:-}" ]; then
    for location in "$VIRTUAL_ENV"/lib/python*/site-packages/unicorn; do
        if [ -f "$location/lib/libunicorn.a" ]; then sdk=$location; break; fi
    done
fi
[ -n "$sdk" ] || invalid
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
driver=''
cleanup() {
    if [ -n "$driver" ]; then kill "$driver" 2>/dev/null || true; fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
tool() {
    src=$here/$1
    if [ "$1" = image ]; then src=$here/../image; fi
    mkdir "$work/$1"
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
reader=${MACHO_IMAGE:-$(tool image)}
native=${RETAIL_LINK:-$(tool retail_link)}
timed=${TIMED_CLOSURE:-$(tool timed_closure)}
"${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -O2 -Wall -Wextra -Werror \
    -I "$sdk/include" "$here/retail_link/unicorn.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$work/host"
version=$("$work/host" --version)
mkfifo "$work/commands" "$work/samples"
execute() {
    "$native" chain-execute "$work/snapshot" "$2" "$work/selected" "$1" "$changes" "$version" \
        >"$work/commands" <"$work/samples" &
    driver=$!
    "$work/host" --trace <"$work/commands" >"$work/samples" 5>"$work/$1"
    wait "$driver"
    driver=''
}
if [ -n "$image" ]; then
    checks=${VECTOR_CHECKS:-$(tool vector_checks)}
    "$native" chain-snapshot "$image" >"$work/snapshot"
    "$checks" canonical "$work/snapshot" >"$work/identity"
    "$reader" index "$work/snapshot" >"$work/index"
    "$checks" link-layout "$work/snapshot" "$work/index" >"$work/layout"
    test "$(cat "$work/layout")" = ok
    echo '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","_mk_fn7"]' >"$work/names"
    "$reader" code "$work/snapshot" "$work/names" >"$work/selected"
    "$checks" link-bodies "$work/snapshot" "$work/selected" >"$work/bodies"
    read -r entry target <"$work/bodies"
    tail -c 7796 "$work/bodies" | head -c 1688 >"$work/batch"
    tail -c 6108 "$work/bodies" >"$work/scalar"
    "$timed" grouped-frame "$work/batch" "$work/scalar" "$entry" "$target" >"$work/depth"
    test "$(cat "$work/depth")" = 1088
    execute chain "$work/index"
    cat "$work/chain"
else
    adapter=${BATCH_ADAPTER:-$(tool batch_adapter)}
    echo '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/names"
    : >"$work/leading"
    : >"$work/collected"
    scalar() {
        "$native" chain-pin "$1" >"$work/pin"
        "$timed" caller-file "$root/niuepay-$1/chain/measure" >"$work/snapshot"
        "$reader" index "$work/snapshot" >"$work/index"
        "$timed" caller-select "$work/snapshot" "$work/index" >"$work/keys"
        "$reader" code "$work/snapshot" "$work/keys" >"$work/functions"
        "$timed" caller-extract "$work/snapshot" "$work/functions" "$work/pin" >"$work/packet"
        { printf '['; cat "$work/packet"; printf ']'; } >"$work/group"
        "$timed" caller-bind "$work/group" >"$work/binding"
        "$timed" caller-bridge "$work/packet" >"$work/bridge"
        "$timed" caller-addresses "$work/packet" >"$work/addresses"
        read -r start batch <"$work/addresses"
        "$adapter" project "$start" "$batch" "$work/bridge" >"$work/project"
        "$reader" code "$work/snapshot" "$work/names" >"$work/selected"
        execute "$1" "$work/packet"
    }
    if [ "$leading" = 1 ]; then scalar leading; fi
    if [ "$collected" = 1 ]; then scalar collected; fi
    "$native" chain-summary "$work/leading" "$work/collected" "$version"
fi
