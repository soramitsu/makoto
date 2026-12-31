#!/bin/sh
# Exercise the same window module, contracts and examples as Learn.
set -eu
seed=${1:?expected normal compiler}
checked=${2:?expected checked compiler}
here=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-signed-bytes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Signed byte vector check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/program"
}
trap_case() {
    rc=0
    "$tmp/program" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail "$1"
}
reject() {
    rc=0
    "$tool" < "$tmp/bad.mkt" > "$tmp/bad.c" 2> "$tmp/log" || rc=$?
    [ "$rc" = 1 ] || fail "$1"
}
mutate() {
    sed "$1" "$tmp/input.mkt" > "$tmp/bad.mkt"
    if cmp -s "$tmp/input.mkt" "$tmp/bad.mkt"; then fail "missing $1"; fi
}

cp "$here/../examples/learn-recursive/src/window.mkt" "$here/../examples/learn-recursive/src/window.spec.mkt" "$tmp/"
cat > "$tmp/main.mkt" <<'MKT'
mod window;
fn main() uses alloc {
    let empty: Vec<i8> = vec_new();
    assert window::drift(&empty) == 0;
    let mut rising: Vec<i8> = vec_new();
    assert window::preview(&rising) == 0;
    assert vec_try_reserve(&mut rising, 1);
    vec_push(&mut rising, i8::MIN);
    assert window::preview(&rising) == 0;
    assert vec_try_reserve(&mut rising, 1);
    vec_push(&mut rising, 127i8);
    assert rising.len() == 2;
    assert rising[0] == -128i8 && rising[1] == i8::MAX;
    assert window::preview(&rising) == 255;
    let mut falling: Vec<i8> = vec_new();
    assert vec_try_reserve(&mut falling, 3);
    vec_push(&mut falling, i8::MAX);
    vec_push(&mut falling, -1);
    vec_push(&mut falling, -128);
    assert falling[1] == -1i8;
    assert window::drift(&falling) == -255;
    assert window::preview(&falling) == -255;
}
MKT
sh "$here/input.sh" "$tmp" window > "$tmp/input.mkt"
cat > "$tmp/bounds.mkt" <<'MKT'
fn first(v: &Vec<i8>) -> i8 { v[0] }
fn main() uses alloc {
    let empty: Vec<i8> = vec_new();
    let x: i8 = first(&empty);
}
MKT
cat > "$tmp/refusals" <<'MKT'
fn main() { let mut v: Vec<i8> = vec_new(); }
fn main() uses alloc { let v: Vec<i8> = vec_new(); vec_push(&mut v, 1); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); vec_push(&v, 1); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); let ok = vec_try_reserve(&v, 1); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); let ok = vec_try_reserve(&mut v, 1i8); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); vec_push(&mut v, 128); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); vec_push(&mut v, -129); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); vec_push(&mut v, 1u8); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); vec_push(&mut v, -1i16); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); let x: u8 = v[0]; }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); let x: i8 = v[0i8]; }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); let x: i8 = vec_remove(&mut v, 0); }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); let x: &Vec<i8> = &v; }
fn main() uses alloc { let mut v: Vec<i8> = vec_new(); let x: Vec<i8> = v; }
fn f(v: Vec<i8>) {} fn main() {}
fn f(v: &mut Vec<i8>) {} fn main() {}
fn f(v: &[i8]) {} fn main() {}
fn f(v: &Vec<i8>) { v[0] = 0; } fn main() {}
fn f(v: &Vec<i8>) uses alloc { vec_push(&mut v, 1); } fn main() {}
fn f(v: &Vec<i8>) uses alloc { let ok = vec_try_reserve(&mut v, 1); } fn main() {}
fn f(v: &Vec<i8>) -> &Vec<i8> { &v } fn main() {}
fn f() -> Vec<i8> uses alloc { let v: Vec<i8> = vec_new(); v } fn main() {}
fn f(v: &Vec<i8>) {} fn g(v: &Vec<i8>) { f(&v[0..0]); } fn main() {}
fn f(v: &Vec<i8>) {} fn main() uses alloc { let v: Vec<i8> = vec_new(); f(&v[0..0]); }
fn f(v: &Vec<i8>) {} fn main() uses alloc { let mut v: Vec<i8> = vec_new(); f(&mut v); }
fn f(v: &Vec<i8>) {} fn main() uses alloc { let v: Vec<u8> = vec_new(); f(&v); }
fn f(v: &Vec<i8>) {} fn main() uses alloc { let v: Vec<i64> = vec_new(); f(&v); }
MKT
for tool in "$seed" "$checked"; do
    "$tool" < "$tmp/input.mkt" > "$tmp/program.c"
    build
    "$tmp/program"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = 4 ] || fail 'window examples'
        build -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
        "$tmp/program"
    fi
    "$tool" < "$tmp/bounds.mkt" > "$tmp/program.c"
    build
    trap_case 'out-of-bounds shared read'
    count=0
    while IFS= read -r program; do
        printf '%s\n' "$program" > "$tmp/bad.mkt"
        reject "$program"
        count=$((count+1))
    done < "$tmp/refusals"
done

# Cover negative elements in the example reader as well as pushed values.
cp "$tmp/input.mkt" "$tmp/extremes.mkt"
cat >> "$tmp/extremes.mkt" <<'MKT'
example drift([-128, 127]) admits 255;
example preview([127, -128]) admits -255;
MKT
"$checked" < "$tmp/extremes.mkt" > "$tmp/program.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = 6 ] || fail 'signed examples'
build -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
"$tmp/program"

# An incorrect proposal must fail even though the executable body is unchanged.
for edit in 's/drift(\[\]) admits 0/drift([]) admits 1/' 's/preview(\[7\]) forbids 7/preview([7]) forbids 0/'; do
    mutate "$edit"
    "$checked" < "$tmp/bad.mkt" > "$tmp/program.c"
    build -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    trap_case "$edit"
done
mutate 's/readings.len() == 0 ==> result == 0/readings.len() == 0 ==> result == 1/'
"$checked" < "$tmp/bad.mkt" > "$tmp/program.c"
build
trap_case 'incorrect postcondition'
for value in 128 -129 8u8; do
    mutate "s/drift(\[8, 4, 3\])/drift([$value, 4, 3])/"
    reject "example element $value"
done
printf 'Signed byte vectors passed both compilers, %s refusals each, bounds checks and four window examples with negative controls.\n' "$count"
