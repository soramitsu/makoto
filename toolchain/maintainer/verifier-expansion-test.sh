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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-expansion.XXXXXXXX")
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
for name in lex tokens; do
    cp "$here/src/$name.mkt" "$here/src/$name.spec.mkt" "$pkg/src/"
done
{
    echo 'mod lex;'
    echo 'mod files;'
    echo 'mod tokens;'
    for name in at next same_token digit end ident; do echo "use lex::$name;"; done
    echo 'use files::append_bytes;'
    echo 'use files::put_decimal;'
    echo 'use files::bytes_equal;'
    echo 'use tokens::opener;'
    echo 'use tokens::closing;'
    for name in stop_record out_byte out_text until identifier premise \
        reserve_serial branch_base pattern_interval model_context_count \
        model_name mdl_cut mdl_uint mdl_find mdl_has mdl_lookup mdl_word \
        mdl_sub mdl_params mdl_choice mdl_allocate mdl_skip mdl_count \
        mdl_combine mdl_return_equal mdl_expand mdl_cached mdl_return_rows mdl_extended mdl_index \
        mdl_archive mdl_occurs mdl_header mdl_same_premises \
        model_weakening host_slice local_ordinal; do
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
test "${hash%% *}" = fad74a97297a965eee6a07c8b47a9b859356b85cb232a4495f72cf853be2ce8e
for edit in '/if serial > 144115188075855871/d' \
    '/if length > 18446744073709551488/d' \
    's/i > 5 || start >= stop/start >= stop/' \
    '/if entry >= meta.len() .*return 0;/d' \
    '/invariant n <= i/d' \
    '/if serial >= 128 { return false; }/d' \
    's/start > stop || stop > cache.len()/start > stop/' \
    '/if count >= 16 { return false; }/d' \
    '/if count > 1022 { return false; }/d' \
    '/if offset >= meta.len() || meta.len() - offset < 2/d'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::' "$work/err"
done
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn main() uses alloc {
    let mut entries: [u64; 1025] = [0; 1025];
    let mut enabled: [u64; 1025] = [0; 1025];
    let mut meta: Vec<u8> = vec_new();
    let indexed = mdl_index(b"!E\0Munit\t0\t\0!R\0\t\t7\x01\0", &mut meta, &mut entries, &mut enabled);
    let index = mdl_find(&meta, &entries, b"unit");
    assert indexed && index == 1 && entries[0] == 1 && entries[2] == meta.len() as u64;
    let mut state: [u64; 3] = [0; 3];
    let mut all: Vec<u8> = vec_new();
    let mut facts: Vec<u8> = vec_new();
    let expanded = mdl_expand(&meta, &entries, index, b"", b"z\x01", b"", &mut all, &mut state, 9, &mut facts);
    let expected = bytes_equal(&facts, b"z = 7\x01");
    assert expanded && expected && state[2] == 1;
    let exhausted = mdl_expand(&meta, &entries, index, b"", b"z\x01", b"", &mut all, &mut state, 0, &mut facts);
    assert !exhausted && state[2] == 1;
    entries[2] -= 1;
    let truncated = mdl_expand(&meta, &entries, index, b"", b"z\x01", b"", &mut all, &mut state, 9, &mut facts);
    assert !truncated && facts.len() == 6;
    let mut spans: [u64; 129] = [0; 129];
    spans[126] = 1;
    spans[127] = 3;
    let mut copy: Vec<u8> = vec_new();
    let cached = mdl_cached(&spans, 126, b"012", &mut copy);
    let bytes = bytes_equal(&copy, b"12");
    assert cached && bytes;
    spans[127] = 4;
    let past = mdl_cached(&spans, 126, b"012", &mut copy);
    let invalid = mdl_cached(&spans, 128, b"012", &mut copy);
    assert !past && !invalid && copy.len() == 2;
    let mut plain: Vec<u8> = vec_new();
    let mut marked: Vec<u8> = vec_new();
    let accepted = mdl_archive(b"f#s1\0True\0", &mut plain, &mut marked);
    let equal = bytes_equal(&plain, &marked);
    let original = bytes_equal(&plain, b"f#s1\0True\0");
    assert accepted && equal && original;
    let malformed = mdl_archive(b"f#s1\0True", &mut plain, &mut marked);
    assert !malformed && plain.len() == 10;
    let last = branch_base(128, 144115188075855870);
    let overflow = branch_base(1, 144115188075855871);
    assert last == 18446744073709551488 && overflow == 0;
    let mut st: [u64; 513] = [0; 513];
    st[0] = 18446744073709551614;
    let final = reserve_serial(&mut st);
    let extra = reserve_serial(&mut st);
    assert final && !extra && st[0] == 18446744073709551615;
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
echo 'Matched 1,389 model goals, rejected ten mutations and ran ten assertions in both modes.'

