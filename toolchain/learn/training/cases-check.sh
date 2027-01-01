#!/bin/sh
# Replay the single-module numeric and probe tests through the installed
# command. Reuse K's recorded packages and independent expected bodies.
set -eu
[ "$#" = 2 ] || { echo 'usage: cases-check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
verify=$(absolute "${NUMERIC_VERIFY:-$2}")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-numeric-cases.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work" "$tmp/out"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../.."
sh toolchain/build-tool.sh "$seed" "$here/ltrain_cases_test.mkt" "$tmp/check" --host \
    --std 'binary64 byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs hex json json_string little_endian path sha256 unicode utf8' -- \
    toolchain/base/diag toolchain/certify/cert_text toolchain/certify/cert_value \
    toolchain/certify/cert_number toolchain/certify/cert_json toolchain/certify/cert_digest "$here/ltrain_messages"
cd "$tmp"
tar -xzf "$here/../numeric_command/recorded.tar.gz"
fail() { echo "numeric case $name failed" >&2; tail -4 events | cut -c1-500 >&2; exit 1; }
for module in exposure contrast pair window meter; do
    cp -R "recorded/packages/$module" "$module"
    "$verify" --package "$tmp/$module" --message-format json check > "$module.checked"
done
set -f
for name in band-32 band-2 meter-12 meter-17 meter-skip drift-32 \
    band-const band-scale dist-r1 dist-r2 dist-r3 dist-r4 dist-r5 dist-side pair-wide band-3 dist-ten pair-128 drift-256; do
    grep "^$name " recorded/cases.txt > request
    [ "$(wc -l < request)" -eq 1 ]
    read -r label module words < request
    [ "$label" = "$name" ]
    set --
    for word in $words; do
        case $word in @*) word=$tmp/recorded/inputs/${word#@} ;; esac
        set -- "$@" "$word"
    done
    rc=0
    "$driver" --package "$tmp/$module" --message-format json learn "$@" --out "$tmp/out/result" > events || rc=$?
    diff -r "recorded/packages/$module" "$module"
    saved=recorded/$name
    if [ -f "$saved/refusal" ]; then
        [ "$rc" = 1 ] && ./check refusal events "$(cat "$saved/refusal")" || fail
    elif [ -f "$saved/unproved" ]; then
        [ "$rc" = 1 ] && ./check "$name" events || fail
    else
        [ "$rc" = 0 ] || fail
        cmp "$module/Kamotsu.toml" out/result/Kamotsu.toml
        cmp "$module/src/$module.spec.mkt" "out/result/src/$module.spec.mkt"
        cmp "$saved/$module.mkt" "out/result/src/$module.mkt"
        mv out/result/learn.json "$name.json"
        "$verify" --package "$tmp/out/result" --message-format json check > checked
        ./check "$name" events "$module.checked" checked "$name.json" "$saved/learn.json" \
            recorded/inputs/pixels.json recorded/inputs/skipped.json || fail
        mv out/result "$name"
    fi
    [ -d out ] && [ ! -L out ] || fail
    find out -mindepth 1 -print > leftovers
    [ ! -s leftovers ] || fail
    echo "$name passed"
done
