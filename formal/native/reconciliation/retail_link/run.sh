#!/bin/sh
# The two emulators run independently. Only a zero frame ends the exchange.
set -eu
case ${1-} in
    --trials) test "$#" -eq 4 || exit 2 ;;
    *) if [ "$#" -ne 3 ]; then
           echo "usage: run.sh {SAIL-STEPS|--unicorn} UNICORN-SDK CHAIN-IMAGE" >&2
           exit 2
       fi ;;
esac
model=$1 sdk=$2 image=$3
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
sail='' driver=''
cleanup() {
    if [ -n "$sail" ]; then kill "$sail" 2>/dev/null || true; fi
    if [ -n "$driver" ]; then kill "$driver" 2>/dev/null || true; fi
    rm -rf "$dir"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
tool() {
    dest=$dir/$1
    src=$here/../$1
    if [ "$1" = image ]; then src=$here/../../image; fi
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$src" "$dest" >&2 || return 1
    echo "$dest"
}
trials=${VECTOR_TRIALS:-$(tool vector_trials)}
if [ "$model" = --trials ]; then
    fields=${IMAGE_FIELDS:-$(tool image_fields)}
    "$fields" timing "$image" >"$dir/code"
else
    checks=${VECTOR_CHECKS:-$(tool vector_checks)}
    native=${RETAIL_LINK:-$(tool retail_link)}
    "$native" snapshot "$image" >"$dir/code"
    "$checks" canonical "$dir/code" >"$dir/identity"
    test -s "$dir/identity"
    "$trials" retail >"$dir/fixture"
fi
if [ "$model" = --unicorn ] || [ "$model" = --trials ]; then
    reader=${IMAGE_TOOL:-$(tool image)}
    stack=${TIMED_CLOSURE:-$(tool timed_closure)}
    printf '%s\n' '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch","_mk_fn7"]' >"$dir/names"
    "$reader" code "$dir/code" "$dir/names" >"$dir/selected"
    if [ "$model" = --trials ]; then
        "$trials" select "$4" "$dir/selected" >"$dir/bodies"
        tail -c 7812 "$dir/bodies" >"$dir/fixture"
        tail -c 7804 "$dir/fixture" | head -c 1688 >"$dir/batch"
    else
        "$reader" index "$dir/code" >"$dir/index"
        "$checks" link-layout "$dir/code" "$dir/index" >"$dir/layout"
        test "$(cat "$dir/layout")" = ok
        "$checks" link-bodies "$dir/code" "$dir/selected" >"$dir/bodies"
        tail -c 7796 "$dir/bodies" | head -c 1688 >"$dir/batch"
    fi
    read -r entry target <"$dir/bodies"
    tail -c 6108 "$dir/bodies" >"$dir/scalar"
    "$stack" grouped-frame "$dir/batch" "$dir/scalar" "$entry" "$target" >"$dir/depth"
    test "$(cat "$dir/depth")" = 1088
fi
"${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 \
    -I "$sdk/include" "$here/unicorn.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o "$dir/host"
version=$("$dir/host" --version)
mkfifo "$dir/requests" "$dir/observations" "$dir/input" "$dir/output"
mode=execute
if [ "$model" = --trials ]; then
    set -- "$trials" execute "$dir/fixture" "$dir/code" "$4" "$version"
elif [ "$model" != --unicorn ]; then
    mode=audit
    "$model" <"$dir/input" >"$dir/output" &
    sail=$!
fi
if [ "$model" != --trials ]; then
    set -- "$native" "$mode" "$dir/code" "$dir/fixture" "$version"
fi
stdbuf -o0 "$@" >"$dir/requests" <"$dir/observations" &
driver=$!
if [ "$mode" = execute ]; then
    "$dir/host" "$model" <"$dir/requests" >"$dir/observations" 5>"$dir/report"
else
    "$dir/host" <"$dir/requests" >"$dir/observations" \
        3>"$dir/input" 4<"$dir/output" 5>"$dir/report"
fi
wait "$driver"
driver=''
if [ -n "$sail" ]; then
    wait "$sail"
    sail=''
fi
cat "$dir/report"
