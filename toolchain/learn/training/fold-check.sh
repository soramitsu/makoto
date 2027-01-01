#!/bin/sh
# Exercise both fixed feature paths and the unbounded recursive implementation.
# TRAIN is the optional test driver from structured_command/build.sh.
set -eu
if [ "$#" != 2 ] && [ "$#" != 3 ]; then echo 'usage: fold-check.sh SEED KAMOTSU [TRAIN]' >&2; exit 2; fi
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
compiler=$(dirname "$driver")/makotoc
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
cases=$here/../structured_command/cases
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-fold.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0}
sh "$here/shapes-build.sh" "$seed" "$tmp/check"
if [ "$#" = 3 ]; then train=$(absolute "$3")
else
    train=$tmp/train
    sh "$here/../structured_command/build.sh" "$seed" "$train"
fi
sh "$here/../structured_command/packages.sh" "$tmp/fixtures"
fail() {
    echo "fold case $name failed" >&2
    tail -3 "$tmp/log" >&2
    tail -2 "$tmp/events" | cut -c1-220 >&2
    exit 1
}
set -f
for name in fold-deep-affine fold-deep fold-auto; do
    grep "^$name|" "$cases/requests.txt" > "$tmp/request"
    IFS='|' read -r label package rank arguments < "$tmp/request"
    cd "$tmp/fixtures/$package"
    out=$tmp/published-$package
    # The archived options have no spaces in their values.
    # shellcheck disable=SC2086
    set -- $arguments
    status=0
    "$driver" --package "$PWD" --message-format json learn "$@" --out "$out" > "$tmp/events" 2> "$tmp/log" || status=$?
    if [ "$name" = fold-deep-affine ]; then
        [ "$status" = 1 ] && "$tmp/check" refused "$tmp/events" || fail
        [ ! -e "$out" ] && [ ! -L "$out" ] || fail
        echo "$name refused as expected"
        continue
    fi
    [ "$status" = 0 ] && "$tmp/check" "$name" "$tmp/events" "$out/learn.json" tree::score tree::preview || fail
    cmp src/tree.spec.mkt "$out/src/tree.spec.mkt"
    if [ "$name" = fold-deep ]; then echo "$name passed"; continue; fi
    sed -n '/pub fn preview/,$p' "$out/src/tree.mkt" > "$tmp/body"
    grep -Fq 'decreases remaining' "$tmp/body" || fail
    if grep -Fq 'score(' "$tmp/body"; then fail; fi
    "$driver" --package "$out" fmt --check > "$tmp/log" 2>&1 || fail
    "$compiler" emit-core "$out" > "$tmp/core" 2> "$tmp/log" || fail
    grep '^fold-static ' "$cases/deep.txt" > "$tmp/deep"
    [ "$(wc -l < "$tmp/deep")" -eq 3 ] || fail
    while read -r _ depth leaf top right expected; do
        actual=$("$train" deep "$depth" "$leaf" "$top" "$right" "$tmp/core" "$@" < /dev/null) || fail
        [ "$actual" = "$expected" ] || fail
        echo "$name depth $depth returned $actual"
    done < "$tmp/deep"
    "$driver" --package "$out" test --native > "$tmp/log" 2>&1 || fail
    echo "$name passed"
done
