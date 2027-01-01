#!/bin/sh
# Propose the 34 states of the retail call from one emulator run. The
# transitions are checked here. The Sail replay of every segment is not.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: run.sh --sdk UNICORN-SDK --image CHAIN-IMAGE --output DIR'; }
invalid() { usage >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
sdk='' image='' output=''
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage; exit 0 ;; esac
    [ "$#" -gt 1 ] && [ -n "$2" ] || invalid
    case $1 in
        --sdk) sdk=$2 ;;
        --image) image=$2 ;;
        --output) output=$2 ;;
        *) invalid ;;
    esac
    shift 2
done
[ -n "$sdk" ] && [ -n "$image" ] && [ -n "$output" ] || invalid
work=$(mktemp -d)
# An early end must not look like success, even where sh reports status 0.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
ask_dir=$work
. "$here/../ask_checker.sh"
tool() {
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here/../$1" "$work/$1" >&2 || return 1
    echo "$work/$1"
}
# The self-hosted driver cannot read these packages yet.
compiled() {
    mkdir "$work/$1.build" || return 1
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$work/$1.build/" || return 1
    "${KAMOTSU:-kamotsu}" --package "$work/$1.build" build >&2 || return 1
    echo "$work/$1.build/target/debug/$1"
}
refuse() { echo "$1" >&2; exit 1; }
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
native=${SEGMENT_TRIAL:-$(tool segment_trial)}
checks=${VECTOR_CHECKS:-$(compiled vector_checks)}
trials=${VECTOR_TRIALS:-$(tool vector_trials)}
link=${RETAIL_LINK:-$(compiled retail_link)}
mkdir "$output"

ask_checker "$link" snapshot "$image" >"$output/image"
ask_checker "$checks" canonical "$output/image" >"$work/identity"
ask_checker "$trials" retail >"$work/fixture"
[ "$(digest "$work/fixture")" = 868250aedd3a87373d120e31be464a1060defc8c4b06b697f7dc3c881212483d ] ||
    refuse 'different retail fixture'
head -c 50000000 "$work/fixture" >"$output/columns"
tail -c 1632 "$work/fixture" >"$output/prefixes"

"${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 \
    -I "$sdk/include" "$here/observe.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$work/host"
ask_checker "$native" setup "$output/image" >"$work/setup"
cat "$output/columns" >>"$work/setup"
"$work/host" <"$work/setup" >"$output/states" 3>"$output/accesses" 4>"$work/after"
rm "$work/fixture"

# Follow the segments in program order. The reader of the retail link checks
# the registers and the eight descriptors at every batch entry.
i=0
while [ "$i" -lt 33 ]; do
    ask_checker "$native" follow "$i" "$output/states" "$output/prefixes" >"$work/ok"
    if [ $((i%2)) = 0 ] && [ "$i" -lt 32 ]; then
        ask_checker "$native" entry "$i" "$output/states" "$output/prefixes" >"$work/entry"
        ask_checker "$link" incoming "$work/entry" >"$work/ok"
    fi
    i=$((i+1))
done
# The stack page and the result come first and may change. All inputs after
# them have to be intact, including every column.
size=$(($(wc -c <"$output/image")+50000200))
before=$(($(wc -c <"$work/setup")-size)) after=$(($(wc -c <"$work/after")-size))
[ "$after" = 4192 ] && cmp -s "$work/setup" "$work/after" "$before" "$after" || refuse 'changed read-only input'
finished=yes
