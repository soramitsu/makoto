#!/bin/sh
# Check the fast body scan against the token-based delimiter matcher
# throughout the compiler, including nested syntax and misleading trivia.
set -eu
seed=$1
checked=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-groups.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/src/tokens.mkt" "$here/src/lex.mkt" "$work/"
cat > "$work/main.mkt" <<'MKT'
mod tokens;
mod lex;
use lex::next;
use lex::skip;
use lex::valid_source;
use tokens::body_close;
use tokens::closing;

fn inspect(s: &[u8]) -> u8 uses io {
    if !valid_source(&s) { return 1; }
    let mut i: usize = skip(&s, 0);
    let mut count: usize = 0;
    while i < s.len()
        decreases s.len() - i
    {
        if s[i] == 123 {
            assert body_close(&s, i) == closing(&s, i);
            count += 1;
        }
        let after = next(&s, i);
        if after <= i { return 1; }
        i = after;
    }
    print_uint(count as u64);
    println();
    0
}

fn main() -> u8 uses io, alloc {
    let mut source: Vec<u8> = vec_new();
    let mut remaining: usize = 16777217;
    while remaining > 0
        decreases remaining
    {
        remaining -= 1;
        match read_byte() {
            Some(byte) => {
                if remaining == 0 || !vec_try_reserve(&mut source, 1) { return 1; }
                vec_push(&mut source, byte);
            }
            None => { return inspect(&source); }
        }
    }
    1
}
MKT
sh "$here/input.sh" "$work" tokens lex > "$work/driver"
cat "$here"/src/*.mkt > "$work/source"
cat > "$work/challenge" <<'MKT'
{ /* ] } /* (( * nested */ } */ [ (11 / 1) ] }
{ // })
  { b"\"}" "abc\\}" b"\x7B" "δ" } }
{ [ ( } ] )
{ // }
MKT
for depth in 127 128 129; do
    awk -v n="$depth" 'BEGIN{printf "{";for(i=1;i<n;i++)printf "(";for(i=1;i<n;i++)printf ")";print "}"}' >> "$work/challenge"
done
for tool in "$seed" "$checked"; do
    "$tool" < "$work/driver" > "$work/test.c"
    cc -std=c11 -Werror=return-type -O2 "$work/test.c" -o "$work/test"
    count=$("$work/test" < "$work/source")
    test "$count" -gt 100
    test "$("$work/test" < "$work/challenge")" -eq 8
    for bad in '{/* }' '{/invalid #[}' '{"unterminated}' '{ ([)] }'; do
        rc=0
        printf 'fn main() %s\n' "$bad" | "$tool" > "$work/bad" 2> "$work/err" || rc=$?
        test "$rc" -eq 1
    done
    echo "Both delimiter scans agree at $count compiler braces and eight adversarial groups."
done
