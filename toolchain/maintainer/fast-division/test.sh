#!/bin/sh
# Test the two standalone modules with the same seed. With a development
# compiler, also run the same signed client through both embedded runtimes.
set -eu
seed=${1:?expected seed}
out=${2:?expected build directory}
mode=${3:-check}
case $mode in quick|check) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
work=$(mktemp -d "$out/tests.XXXXXXXX")
echo "Division results in $work"

build() {
    "$1" < "$2" > "$work/$3.c"
    set -- "$work/$3.c" -o "$work/$3"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@"
}
compare() {
    printf '%s' "$2" > "$work/request"
    for variant in old new; do
        log=$work/$variant-$1-$2
        rc=0
        "$work/$variant-$1" < "$work/request" > "$log.out" 2> "$log.err" || rc=$?
        [ "$rc" = "$3" ] || { cat "$log.err" >&2; exit 1; }
        if [ "$rc" = 101 ]; then
            grep -Fxq 'Makoto runtime check failed' "$log.err"
        else
            test ! -s "$log.err"
        fi
    done
    cmp "$work/old-$1-$2.out" "$work/new-$1-$2.out"
    cmp "$work/old-$1-$2.err" "$work/new-$1-$2.err"
}
for version in old new; do
    src=$out/original.mkt
    if [ "$version" = new ]; then src=$out/runtime/magnitude.mkt; fi
    sed '/^fn main() {}/d' "$src" > "$work/$version.mkt"
    cat "$here/limbs.mkt" >> "$work/$version.mkt"
    build "$seed" "$work/$version.mkt" "$version-limbs"
done
compare limbs '' 0
[ "$(wc -l < "$work/new-limbs-.out")" -eq 2481 ]
for bad in z q r; do compare limbs "$bad" 101; done
echo 'Matched 2481 limb records and three buffer and divisor refusals.'

if [ "$mode" = check ]; then
    build "$seed" "$here/bigint.mkt" old-bigint
    build "$out/compiler" "$here/bigint.mkt" new-bigint
    compare bigint '' 0
    compare bigint q 101
    compare bigint r 101
    compare bigint d 0
    [ "$(wc -c < "$work/new-bigint-d.out")" -eq 39936 ]
    build "$seed" "$here/carry.mkt" old-carry
    build "$out/checked" "$here/carry.mkt" new-carry
    compare carry '' 0
    echo 'Matched signed division, decimal output, zero traps and Euclidean rounding.'
    # magnitude-test.sh locates the embedded source and test relative to itself.
    mkdir -p "$out/tests"
    cp "$host/tests/magnitude.mkt" "$out/tests/"
    cp "$host/magnitude-test.sh" "$out/"
    sh "$out/magnitude-test.sh" "$out/compiler" "$out/checked"
    sh "$host/bigint-test.sh" "$out/compiler" "$out/checked"
fi
if [ "${BENCH:-0}" = 1 ]; then sh "$here/bench.sh" "$work"; fi
