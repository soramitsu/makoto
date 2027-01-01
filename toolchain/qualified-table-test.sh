#!/bin/sh
# Public tables and nested record constants require exact declaration
# identity, even when another module exports the same field names.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-public-tables.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Public tables failed ($1)" >&2; exit 1; }
cat > "$tmp/good" <<'MKT'
mod basis;
mod other;
mod job;
fn main() {
    let amount = job::sum();
    assert amount == 53;
}
#file basis
#[derive(Copy)]
pub struct Level { pub depth: u64 }
pub const WORDS: [u64; 2] = [20u64, 30u64];
#file other
#[derive(Copy)]
pub struct Level { pub depth: u64 }
pub const WORDS: [u64; 2] = [2u64, 3u64];
#file job
#[derive(Copy)]
struct Pair { left: basis::Level, right: basis::Level }
const START: basis::Level = basis::Level { depth: 1 };
const WRONG: other::Level = other::Level { depth: 6 };
const BASE: Pair = Pair {
    right: basis::Level { depth: 2 }, left: START
};
pub fn sum() -> u64 {
    let pair: Pair = BASE;
    assert pair.left.depth == 1 && pair.right.depth == 2;
    let row = [basis::WORDS[0], basis::WORDS[1]];
    let copy = basis::WORDS[0];
    assert copy == row[0] && basis::WORDS.len() == 2;
    assert other::WORDS[0] == 2;
    return row[0] + row[1] + pair.left.depth + pair.right.depth;
}
MKT
reject() {
    sed "$1" "$tmp/good" > "$tmp/bad"
    if cmp -s "$tmp/good" "$tmp/bad"; then fail "no edit $1"; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/error.c" 2> "$tmp/log" || rc=$?
    [ "$rc" = 1 ] && [ -s "$tmp/log" ] || fail "$1"
    count=$((count+1))
}
for tool in "$1" "$2"; do
    "$tool" < "$tmp/good" > "$tmp/app.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/app.c" -o "$tmp/app"
    "$tmp/app"
    count=0
    reject 's/pub struct Level/struct Level/'
    reject 's/pub depth/depth/'
    reject 's/^const START: basis::Level/const START: other::Level/'
    reject 's/left: START/left: WRONG/'
    reject 's/left: START/left: BASE/'
    reject 's/left: START/left: missing/'
    reject 's/right: basis::Level { depth: 2 }/right: other::Level { depth: 2 }/'
    reject 's/right: basis::Level { depth: 2 }/right: basis::Level { depth: 2u32 }/'
    reject 's/left: START/right: START/'
    reject 's/left: START/no_such_field: START/'
    reject 's/, left: START//'
    reject 's/left: START/left: START, left: START/'
    reject 's/depth: 2 }/depth: 2, depth: 3 }/'
    reject 's/basis::WORDS\[1\]/basis::MISSING[1]/'
    reject 's/let copy = basis::WORDS/let copy = missing::WORDS/'
    reject 's/pub const WORDS/const WORDS/'
    reject 's/basis::WORDS.len()/basis::WORDS.len(0)/'
    reject 's/basis::WORDS\[1\]/basis::WORDS[true]/'
    reject 's/let copy = basis::WORDS/let copy: u8 = basis::WORDS/'
    reject 's/20u64, 30u64/20u64, 30u32/'
    sed 's/basis::WORDS\[1\]/basis::WORDS[2]/' "$tmp/good" > "$tmp/past"
    "$tool" < "$tmp/past" > "$tmp/past.c"
    "${CC:-cc}" "$@" "$tmp/past.c" -o "$tmp/past"
    rc=0
    "$tmp/past" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail bounds
done
echo "Public table checks passed both modes, a bounds trap and $count refusals."
