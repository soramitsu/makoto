#!/bin/sh
# Exercise the complete pinned packages and the nominal typing rules.
set -eu
compiler=${1:?supply a compiler}
package=${2:?supply a package driver}
checked=${3:?supply a checked compiler}
catalog=${4:-}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-enum.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() { printf 'enum regression failed (%s)\n' "$1" >&2; exit 1; }

build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    cc -std=c11 -O0 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/test"
}

trap_check() {
    sed "$2" "$tmp/$1.input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/$1.input"; then fail "$1 missing mutation"; fi
    build "$checked" "$tmp/changed"
    status=0
    "$tmp/test" > "$tmp/log" 2>&1 || status=$?
    [ "$status" = 101 ] || fail "$1 expected runtime failure for $2"
}

# The cold kit runs the language cases. The maintainer run supplies
# the additional source catalog with the upstream library manifests.
if [ "$#" = 4 ]; then
    for name in hex base64; do
        "$package" source "$catalog/$name" > "$tmp/$name.input"
        [ "$(grep -c '^#\[test\]' "$tmp/$name.input")" -eq 3 ] || fail "$name test count"
        for tool in "$compiler" "$checked"; do
            build "$tool" "$tmp/$name.input"
            "$tmp/test" || fail "$name original tests"
        done
    done

    # False claims in the unmodified companion’s model, branch, or frame.
    trap_check hex 's/55 + n/56 + n/'
    trap_check hex 's/e.offset < input.len()/e.offset > input.len()/'
    trap_check hex 's/!result ==> output == old(output)/!result ==> output != old(output)/'
    trap_check base64 's/== 4 \* (size/== 5 * (size/'
    trap_check base64 's/output\[i\] == old(output)\[i\]/output[i] != old(output)[i]/'
    echo 'Hex and base64 passed in both modes, including five false contracts.'
fi

cat > "$tmp/direct" <<'MK'
enum Grade { A, B, C }
enum Flag { A, B }
fn score(g: Grade) -> u8 {
    match g {
        Grade::B => 1,
        Grade::A => 2,
        Grade::C => 3,
    }
}
fn lift(f: Flag) -> Option<Grade> {
    if f == Flag::A { return Some(Grade::A); }
    None
}
fn main() {
    let top = Grade::C;
    assert top != Grade::B;
    assert score(top) == 3;
    assert score(Grade::A) == 2;
    assert score(Grade::B) == 1;
    let choice = match top { Grade::A => Flag::A, Grade::C => Flag::B, Grade::B => Flag::A };
    let got = lift(choice);
    assert got == None;
    let more = Some(Grade::A);
    assert more == lift(Flag::A);
    match more {
        Some(g) => { assert score(g) == 2; }
        None => { assert false; }
    }
}
MK
cat > "$tmp/scoped" <<'MK'
mod a;
mod b;
use a::Color;
fn main() {
    let val = Color::Blue;
    assert a::roundtrip(val) == Color::Blue;
    assert b::works();
}
#file a
pub fn roundtrip(c: Color) -> Color { c }
#file b
pub fn works() -> bool { Color::Blue == Color::Blue }
#spec a
pub enum Color { Red, Blue }
pub fn roundtrip(c: Color) -> Color ensures result == c;
#spec b
enum Color { Green, Blue }
pub fn works() -> bool;
MK
for tool in "$compiler" "$checked"; do
    for name in direct scoped; do
        build "$tool" "$tmp/$name"
        "$tmp/test" || fail "$name original"
    done
done

refused=0
reject() {
    printf '%s\n' "$2" > "$tmp/refusal"
    for tool in "$compiler" "$checked"; do
        status=0
        "$tool" < "$tmp/refusal" > "$tmp/refusal.c" 2> "$tmp/error" || status=$?
        [ "$status" = 1 ] || fail "$1 expected compiler refusal"
    done
    refused=$((refused + 1))
}
reject empty 'enum State {} fn main() {}'
reject duplicate 'enum State { Up, Up } fn main() {}'
reject duplicate_type 'enum S { A } enum S { B } fn main() {}'
reject lowercase_type 'enum state { Up } fn main() {}'
reject reserved_type 'enum Option { Up } fn main() {}'
reject reserved_variant 'enum State { None } fn main() {}'
reject payload 'enum State { Up(u8) } fn main() {}'
reject struct_variant 'enum State { Up { x: u8 } } fn main() {}'
reject discriminant 'enum State { Up = 1 } fn main() {}'
reject visibility 'enum State { pub Up } fn main() {}'
reject separator 'enum State { A B } fn main() {}'
decl='enum S { One, Two } enum T { One, Two }'
reject unscoped "$decl fn main() { let a: S = One; }"
reject missing "$decl fn main() { let a = S::Three; }"
reject mixed "$decl fn main() { assert S::One != T::One; }"
reject numeric "$decl fn main() { let a: T = 1; }"
reject cast "$decl fn main() { let a: u8 = S::One as u8; }"
reject struct "$decl fn main() { let a = S { One: 0 }; }"
reject order "$decl fn main() { assert S::One < S::Two; }"
reject wrong_call "$decl fn test(a: T) {} fn main() { test(S::Two); }"
reject option "$decl fn main() { let a: Option<T> = Some(S::One); }"
reject mixed_choice "$decl fn main() { let a = if true { S::One } else { T::One }; }"
reject bad_value "$decl fn main() { let a: u8 = match S::Two { S::One => 1u8, S::Two => false }; }"
reject arm_type "$decl fn main() { match S::One { S::One => {}, T::Two => {} } }"
reject arm_repeat "$decl fn main() { match S::One { S::One => {}, S::One => {} } }"
reject arm_missing "$decl fn main() { match S::One { S::One => {} } }"
reject arm_unknown "$decl fn main() { match S::One { S::One => {}, S::Three => {} } }"
reject arm_option "$decl fn main() { match S::One { S::One => {}, None => {} } }"
reject arm_extra "$decl fn main() { match S::One { S::One => {}, S::Two => {}, S::One => {} } }"
reject private 'mod a; use a::E; fn main() { let e = E::A; }
#file a
enum E { A }'
reject implicit 'mod a; fn main() { let e = E::A; }
#file a
pub enum E { A }'
reject borrowed_branch 'fn main() { let a = [1u8; 1]; let b = if true { b"x" } else { &a }; }'
awk 'BEGIN { printf "enum E {"; for (i = 0; i < 129; i++) printf "V%d,",i; print "} fn main() {}" }' > "$tmp/excess"
reject excess_variants "$(cat "$tmp/excess")"
printf 'Makoto exhaustive enum matching and %s refusals passed\n' "$refused"
