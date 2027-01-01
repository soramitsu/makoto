#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-index.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Record index check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod first;
mod second;
mod third;
use second::Row;
use third::copy;
fn main() {
    let x: Row = Row { code: 37u32 };
    let y: first::Row = first::Row { code: 9u8 };
    let result_value: Option<Row> = copy(x);
    assert result_value == Some(x);
    assert y.code == 9u8;
}
#file first
// #file second pub struct Row { code: bool }
#[derive(Copy)] pub struct Row { pub code: u8 }
#file second
#[derive(Copy)] pub struct Row { pub code: u32 }
#file third
use second::Row;
type Words = [u32; 2];
pub fn copy(x: Row) -> Option<Row> {
    let pair: Words = [37u32; 2];
    if pair[1] == x.code { return Some(x); }
    None
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/pub code: u8/code: u8/'
reject 's/pub code: u32/code: u32/'
reject 's/pub struct Row { pub code: u8/struct Row { pub code: u8/'
reject 's/pub struct Row { pub code: u32/struct Row { pub code: u32/'
reject 's/let x: Row/let x: first::Row/'
reject 's/let y: first::Row/let y: Row/'
reject 's/copy(x);/copy(y);/'
reject '/^use second::Row;/d'
reject '/^#file third/,/^type Words/s/use second::Row;/use first::Row;/'
reject 's/type Words = \[u32/type Words = [u64/'
reject '/^type Words/d'
reject 's/let pair: Words/let pair: Missing/'
echo 'Record imports, duplicate spellings in separate modules, alias resolution and 12 refusals passed.'

# The S1 observer uses more than 16384 catalog cells and the complete
# package tool uses more than 40960. Resolve the same late declarations
# in each case, including a referenced constant in another file.
cp "$work/main.mkt" "$work/small.mkt"
for padding in 8192 16384 20480; do
    awk -v padding="$padding" '
        /^#file second$/ {
            for (i = 0; i < padding; i++) printf "const K%u: u32 = %uu32;\n", i, i
        }
        /let pair: Words/ { sub(/37u32/, "NEEDLE") }
        { print }
        /^#file third$/ { print "const NEEDLE: u32 = 37u32;" }
    ' "$work/small.mkt" > "$work/main.mkt"
    for tool in "$seed" "$checked"; do
        build "$tool" "$work/main.mkt"
        "$work/test"
    done
    reject 's/pub code: u32/code: u32/'
    reject '/^#file third/,/^type Words/s/use second::Row;/use first::Row;/'
    reject 's/type Words = \[u32/type Words = [u64/'
    reject 's/^const NEEDLE:/const DIFFERENT:/'
    echo "Record lookup past $((2 * padding)) cells and four changed declarations checked."
done
