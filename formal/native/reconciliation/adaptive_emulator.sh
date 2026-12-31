#!/bin/sh
# Only the pinned instruction region is mapped into Unicorn. A private
# process streams architectural observations, without the expected bytes.
set -eu
usage() {
    echo 'usage: adaptive_emulator.sh --evidence DIR [--mutations] [--unicorn-sdk DIR]'
}
invalid() { usage >&2; exit 2; }
root='' changes=0 sdk=${UNICORN_SDK:-}
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --mutations) changes=1; shift; continue ;;
        --evidence|--unicorn-sdk)
            [ "$#" -gt 1 ] || invalid
            case $2 in -*) invalid ;; esac
            flag=$1 value=$2; shift 2 ;;
        --evidence=*|--unicorn-sdk=*) flag=${1%%=*} value=${1#*=}; shift ;;
        *) invalid ;;
    esac
    [ -n "$value" ] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $flag in --evidence) root=$value ;; --unicorn-sdk) sdk=$value ;; esac
done
[ -n "$root" ] || invalid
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
    sh "$here/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$src" "$work/$1" >&2 || return 1
    echo "$work/$1"
}
reader=${MACHO_IMAGE:-$(tool image)}
trials=${VECTOR_TRIALS:-$(tool vector_trials)}
"${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 \
    -I "$sdk/include" "$here/retail_link/unicorn.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$work/host"
version=$("$work/host" --version)
pins=$here/adaptive_release/pins.json
echo '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/selector"
mkfifo "$work/requests" "$work/observations"
mkdir "$work/results"
for name in adaptive valid-first payment-first collected leading residual; do
    case $name in
        adaptive) dir=niuepay-range-checks/faster-chain ;;
        valid-first) dir=niuepay-valid-first/first/chain ;;
        *) dir=niuepay-$name/chain ;;
    esac
    "$reader" code "$root/$dir/measure" "$work/selector" >"$work/selected"
    stdbuf -o0 "$trials" scalar "$work/selected" "$pins" "$name" "$changes" \
        >"$work/requests" <"$work/observations" &
    driver=$!
    "$work/host" --stores <"$work/requests" >"$work/observations" 5>"$work/results/$name"
    wait "$driver"
    driver=''
done
"$trials" scalar-report "$work/results" "$pins" "$version"
