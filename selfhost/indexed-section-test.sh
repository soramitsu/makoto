#!/bin/sh
# Each section uses identical private declarations, record names and
# array aliases. Check both sides of file and companion boundaries.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sections.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
{
    i=1
    while [ "$i" -le 33 ]; do
        echo "mod pack$i;"
        i=$((i + 1))
    done
    echo 'fn secret() -> u8 { 0 }'
    echo 'fn main() { assert secret() == 0;'
    i=1
    while [ "$i" -le 33 ]; do
        echo "assert pack$i::read() == $i;"
        i=$((i + 1))
    done
    echo '}'
    i=1
    while [ "$i" -le 33 ]; do
        echo "#file pack$i"
        echo "const NUMBER: u8 = $i;"
        echo 'type Row = [u8; 2];'
        echo 'fn secret() -> u8 { NUMBER }'
        echo 'fn sample() -> Option<Row> { Some([secret(), 0]) }'
        echo 'pub fn read() -> u8 { let a = sample(); match a { Some(v) => v[0], None => 0 } }'
        i=$((i + 1))
    done
    i=1
    while [ "$i" -le 33 ]; do
        echo "#spec pack$i"
        echo "pub fn read() -> u8 ensures result == $i;"
        i=$((i + 1))
    done
} > "$tmp/input"
for compiler in "$@"; do
    "$compiler" < "$tmp/input" > "$tmp/out.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/out.c" -o "$tmp/test"
    "$tmp/test"
    for i in 1 16 17 32 33; do
        sed "s/pack$i::read()/pack$i::secret()/" "$tmp/input" > "$tmp/bad"
        code=0
        "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || code=$?
        [ "$code" = 1 ] || exit 1
    done
done
echo 'All 33 modules resolved private names and option aliases. Five out-of-scope calls were rejected.'
