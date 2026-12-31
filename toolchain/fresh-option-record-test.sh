#!/bin/sh
# Return scalar records directly from fresh calls in Some, with one evaluation per call.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fresh-option-record.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Value;
fn wrap(x: u64) -> Option<Value> uses io
    ensures match result {
        Some(v) => v.bits == x + 2 && v.valid,
        None => x == 0,
    }
{
    if x == 0 { return None; }
    if x == 1 { return Some(rows::make(3)); }
    Some(rows::make(x + 2))
}
fn show(x: u64) -> bool uses io {
    let value = match wrap(x) {
        Some(v) => v,
        None => { return x == 0; },
    };
    value.bits == x + 2 && value.valid
}
fn main() uses io {
    let first = show(1);
    let second = show(4);
    let none = show(0);
    let third = match rows::own(9) {
        Some(v) => v,
        None => { return; },
    };
    assert third.bits == 9 && third.valid;
    let fourth = rows::own(0);
    assert first && second && none;
}
#file rows
pub fn make(x: u64) -> Value uses io {
    print_uint(x);
    Value { bits: x, valid: true }
}
pub fn own(x: u64) -> Option<Value> uses io {
    if x == 0 { return Some(make(8)); }
    Some(make(x))
}
#spec rows
pub struct Value { pub bits: u64, pub valid: bool }
pub fn make(x: u64) -> Value uses io
    ensures result.bits == x && result.valid;
pub fn own(x: u64) -> Option<Value> uses io
    ensures match result {
        Some(v) => v.bits == (if x == 0 { 8 } else { x }) && v.valid,
        None => false,
    };
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app" > "$work/out"
    printf 3698 > "$work/expected"
    cmp "$work/out" "$work/expected"
    for change in 's/rows::make(3)/rows::missing(3)/' \
        's/rows::make(3)/missing::make(3)/' \
        's/rows::make(3)/rows::make()/' \
        's/rows::make(3)/rows::make(false)/' \
        's/rows::make(3)/rows::make(3, 4)/' \
        's/rows::make(3)/rows::make(3).bits/' \
        's/rows::make(3)/rows::make(3), rows::make(4)/' \
        's/rows::make(3)/rows::make(3) + 1/' \
        's/rows::make(3)/rows::own(3)/' \
        's/rows::make(x + 2)/\&rows::make(x + 2)/' \
        's/return Some(rows::make(3))/let saved = rows::make(3); let moved = saved; return Some(saved)/' \
        's/Some(make(x))/let saved = make(x); Some(\&saved)/' \
        's/Some(make(x))/let pending: Option<Value> = Some(make(x)); pending/' \
        's/Some(make(x))/Some(make(true))/' \
        's/^fn wrap(.*uses io$/fn wrap(x: u64) -> Option<Value>/' \
        's/pub fn own(x: u64) -> Option<Value> uses io/pub fn own(x: u64) -> Option<Value>/' \
        's/^pub fn make/fn make/' \
        's/^fn wrap(x: u64) -> Option<Value>/struct Other { bits: u64, valid: bool } fn wrap(x: u64) -> Option<Other>/' \
        's/valid: true/valid: true, data: vec_new()/;s/pub valid: bool/pub valid: bool, pub data: Vec<u8>/;s/uses io/uses io, alloc/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/rows::make(3)/rows::make(4)/' \
        's/rows::make(x + 2)/rows::make(x + 3)/' \
        's/return x == 0/return x != 0/' \
        's/third.bits == 9/third.bits == 8/' \
        's/bits: x/bits: x + 1/' \
        's/Some(make(x))/Some(make(x + 1))/' \
        's/valid: true/valid: false/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'fresh-option-record-test passed with 19 refusals and seven traps.'
