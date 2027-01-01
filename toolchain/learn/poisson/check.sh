#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-poisson-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/build.sh" "$seed" "$tmp/fit" "$tmp/tests"
"$tmp/tests"
printf '10,20\n1,0\n1,0\n0,1\n' | "$tmp/fit" > "$tmp/got"
printf '0.1875,0.05625\n' | diff -u - "$tmp/got"
for bad in '' '1\n' '2,1\n0\n' '1\n2\n' '1\n1' '1\n1,\n' '1\n-1\n' '1\nNaN\n' '0\n1\n' '1,1\n0,0\n'; do
    if printf '%b' "$bad" | "$tmp/fit" > "$tmp/got" 2> "$tmp/error"; then
        echo "unexpected acceptance of $bad" >&2
        exit 1
    fi
    test ! -s "$tmp/got"
    grep -q '^poisson: no fit' "$tmp/error"
done
sh "$here/build.sh" --grouped "$seed" "$tmp/grouped" "$tmp/grouped-tests"
"$tmp/grouped-tests"
printf '0,2,0\n10,1,1,0\n10,2,2,0\n' | "$tmp/grouped" > "$tmp/model"
awk -F, 'NF != 33 || $1 != 0.1 || $2 != 1 || $33 != 1 {exit 1}' "$tmp/model"
printf '1,4,3,40\n4,2\n2,0\n1,1\n4,0\n' | "$tmp/grouped" > "$tmp/got"
printf '3\n' | diff -u - "$tmp/got"
printf '1,4,3,50\n4,2\n2,0\n1,1\n4,0\n' | "$tmp/grouped" > "$tmp/got"
printf '0\n' | diff -u - "$tmp/got"
for bad in '0,2,0\n1,0,1,1\n' '0,2,0\n5,2,1,32\n' '1,2,1,1\n3,5\n' '1,2,0,0\n1,1'; do
    if printf '%b' "$bad" | "$tmp/grouped" > "$tmp/got" 2> "$tmp/error"; then
        echo "unexpected grouped acceptance of $bad" >&2
        exit 1
    fi
    test ! -s "$tmp/got"
    grep -q '^grouped: invalid' "$tmp/error"
done
printf '2,3,0\n2,1\n8,4\n21,0\n' | "$tmp/grouped" > "$tmp/got"
printf '4\n' | diff -u - "$tmp/got"
printf '3,720,1,6,24\n0,0,0,0\n0,0,1,1\n2,2,2,2\n' | "$tmp/grouped" > "$tmp/got"
printf '0\n2\n4\n' | diff -u - "$tmp/got"
for bad in '3,720,6,1,24\n1,1,1,1\n' '3,720,1,6,24\n1,1,1,1\n1,1,2,1\n' '3,720,1,6,24\n0,1,1\n'; do
    if printf '%b' "$bad" | "$tmp/grouped" > "$tmp/got" 2> "$tmp/error"; then
        echo "unexpected scan acceptance of $bad" >&2
        exit 1
    fi
    test ! -s "$tmp/got"
    grep -q '^grouped: invalid' "$tmp/error"
done
printf '4,100,1,5,0\n80,99,32\n' | "$tmp/grouped" > "$tmp/got"
printf '1,0,0,0,0,0\n' | diff -u - "$tmp/got"
for bad in '4,100,1,5,0\n80,100,32\n' '4,100,1,5,0\n80,99,1\n80,99,2\n' '4,100,1,5,0\n80,79,1\n'; do
    if printf '%b' "$bad" | "$tmp/grouped" > "$tmp/got" 2> "$tmp/error"; then
        echo "unexpected acceptance of instrument records" >&2
        exit 1
    fi
    test ! -s "$tmp/got"
    grep -q '^grouped: invalid' "$tmp/error"
done
