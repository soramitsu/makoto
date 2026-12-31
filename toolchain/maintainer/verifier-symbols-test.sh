#!/bin/sh
# Extract the actual verifier functions before loan lifting, so the
# identity is independent of unrelated offsets in the full source.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-symbols.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
for ext in mkt spec.mkt; do
    sed -n '/^pub fn put_decimal(/,$p' "$here/tools/files.$ext" >> "$pkg/src/files.$ext"
done
for name in lex number tokens; do
    cp "$here/src/$name.mkt" "$here/src/$name.spec.mkt" "$pkg/src/"
done
{
    echo 'mod lex;'
    echo 'mod files;'
    echo 'mod number;'
    echo 'mod tokens;'
    for name in at next same_token digit end ident literal_next literal_byte; do echo "use lex::$name;"; done
    echo 'use files::append_bytes;'
    echo 'use files::put_decimal;'
    echo 'use number::number_type;'
    echo 'use number::number_value;'
    for name in qualified_type out_byte identifier width compatible quote \
        copy_scope copy_bindings rendered_value rendered_arithmetic \
        rendered_literal modulus kind_text byte_literal push_argument \
        store_binding symbol_name formal_symbol current_slot read_symbol \
        closed_value map_value advance note_write live_binder assumption \
        copy_cell signed_kind; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/renderer.mkt"
    done
    echo 'fn main() {}'
} > "$work/group"
"$lift" < "$work/group" > "$pkg/src/main.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
test "${hash%% *}" = d1f9cad079a99b84f180de6ee298497007858e490fe3673358aad773d797db67
for edit in '/if op >= s.len() { return 0; }/d' \
    '/if n > 9223372036854775807/d' \
    's/ || want > 18446744073709547519//' \
    's/used >= 125 || //' \
    's/ || slot > 500//' \
    '/if value\[2\] > 18446744073708551615/d' \
    '/if env\[512\] > 65535/d' \
    's/count == 0 || count > 125/count == 0/' \
    '/invariant source <= p/d' \
    '/invariant source <= term.len()/d' \
    '/if depth >= term.len()/d' \
    '/if next_id == 18446744073709551615/d'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::' "$work/err"
done
# Check the same functions in both compiler modes, including the last legal slot.
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() { return false; }
    let mut i: usize = 0;
    while i < a.len()
        decreases a.len() - i
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    return true;
}
fn main() uses alloc {
    let mut env: [u64; 513] = [0; 513];
    let mut st: [u64; 513] = [0; 513];
    let mut v: [u64; 8] = [0; 8];
    let source = b"&mut x";
    env[0] = 124;
    let last = formal_symbol(&mut env, 5, 8, 6, 0, false);
    let excess = formal_symbol(&mut env, 5, 16, 1, 0, false);
    assert last && !excess && env[0] == 125 && env[501] == 196616;
    st[500] = 9;
    let read = read_symbol(&env, &st, 500, &mut v);
    let unaligned = read_symbol(&env, &st, 499, &mut v);
    let past = read_symbol(&env, &st, 504, &mut v);
    assert read && !unaligned && !past && v[0] == 8 && v[1] == 9 && v[2] == 5 && v[3] == 6;
    let mut writes: [u64; 513] = [0; 513];
    let first = note_write(&source, &env, 0, 9, &v, 1, &mut writes);
    let duplicate = note_write(&source, &env, 0, 9, &v, 2, &mut writes);
    assert first && !duplicate && writes[4] == 500 && writes[5] == 9 && writes[8] == 0;
    let mut other: [u64; 513] = [0; 513];
    let high = formal_symbol(&mut other, 1, 65536, 0, 0, true);
    let zero = formal_symbol(&mut other, 1, 0, 0, 0, true);
    assert !high && !zero && other[0] == 0;
    let mapped = map_value(&mut other, 1, &v, true, true);
    assert mapped && other[5] == 262152 && other[7] == 1000005;
    v[2] = 18446744073709551615;
    let rejected = map_value(&mut other, 1, &v, true, true);
    assert !rejected && other[0] == 1;
    let mut fresh: [u64; 1] = [0; 1];
    let mut ctx: Vec<u8> = vec_new();
    let ok = assumption(b"(b0_x : Int)", b"(\xe2\x88\x80 b0_x, b0_x) b0_x", &mut fresh, &mut ctx);
    let renamed = same_bytes(&ctx, b"(\xe2\x88\x80 z0, z0) b0_x");
    assert ok && fresh[0] == 1 && renamed;
    let invalid = assumption(b"", b")", &mut fresh, &mut ctx);
    fresh[0] = 18446744073709551615;
    let exhausted = assumption(b"(b0 : Int)", b"(\xe2\x88\x83 b0, b0)", &mut fresh, &mut ctx);
    assert !invalid && !exhausted && fresh[0] == 18446744073709551615;
    let mut text: Vec<u8> = vec_new();
    let op = rendered_arithmetic(b"<< 63", 0, 3, 5, 10, 64, b"x", 64, b"63", 1, &mut text);
    let shifted = same_bytes(&text, b"x * (9223372036854775808 : Int)");
    assert op == 64 && shifted;
    let mut items: [u64; 513] = [0; 513];
    items[512] = 159;
    let mut literal: Vec<u8> = vec_new();
    let tag = rendered_literal(b"18446744073709551616", &items, 0, 1, &mut literal);
    let wide = same_bytes(&literal, b"(18446744073709551616 : Int)");
    assert tag == 4097 && wide;
    let mut converted: Vec<u8> = vec_new();
    let value = rendered_value(b"true", 4100, 2, true, &mut converted);
    let predicate = same_bytes(&converted, b"(true = true)");
    assert value == 2 && predicate;
}
MKT
sed -n '/^#file lex/,$p' "$work/source" >> "$work/run"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    "$work/program"
done
echo 'Matched 1,517 symbol and expression goals, rejected twelve mutations and ran eleven assertions in both modes.'

