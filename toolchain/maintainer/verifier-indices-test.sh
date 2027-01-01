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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-indices.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
{
    echo 'mod files;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in equal_spans unique_symbol substitute_name first_index term_end is_list \
        updated_list mark_symbols symbol_digit token_bytes balanced letters literal; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/abstracted.mkt"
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
test "${hash%% *}" = 2790d0b16f064f52b657b58f134b590ccce35b93360008eabd5c07b3e0fdfacb
for edit in '/if l >= r || r > s.len() { return false; }/d' \
    '/invariant start <= p/d' \
    '/if q > b { return false; }/d' \
    '/if i > 8189/d' \
    '/invariant 0 < depth/d' \
    '/if l > r || r > s.len() { return false; }/d' \
    '/invariant p < i/d' \
    '/if digit < 48 || digit > 57/d' \
    '/if id >= 1024/d' \
    's/ || r - l < 9//'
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
    let term = b"(Makoto.Seq.get xs i)";
    let first = first_index(&term, 0);
    let absent = first_index(b"(Makoto.Seq.get xs)", 0);
    let stop = term_end(&term, 0);
    assert first == 19 && absent == 0 && stop == term.len();
    let mut table: [u64; 8193] = [0; 8193];
    table[1] = 8;
    table[4] = 16;
    table[5] = 18;
    table[6] = 4;
    let list = is_list(&term, &table, 16, 18);
    let wrong = is_list(&term, &table, 19, 20);
    let direct = updated_list(&term, &table, 16, 18);
    assert list && !wrong && direct == 16;
    let updated = b"(Makoto.Seq.update xs i v)";
    table[4] = 19;
    table[5] = 21;
    let base = updated_list(&updated, &table, 0, updated.len());
    table[1] = 8194;
    let oversized = is_list(&updated, &table, 19, 21);
    assert base == 19 && !oversized;
    let mut seen: [u64; 1024] = [0; 1024];
    let fresh = mark_symbols(b"x1023", 0, 5, &mut seen, true);
    let hit = mark_symbols(b"x1023", 0, 5, &mut seen, false);
    let invalid = mark_symbols(b"x1024", 0, 5, &mut seen, true);
    assert !fresh && hit && !invalid && seen[1023] == 1;
    let mut text: Vec<u8> = vec_new();
    let replaced = substitute_name(b"x1 x11 x1", 0, 9, 0, 2, b"a", &mut text);
    let exact = bytes_equal(&text, b"a x11 a");
    assert replaced && exact;
    let qualified = substitute_name(b"r.x1", 0, 4, 2, 4, b"b", &mut text);
    let shadowed = unique_symbol(b"x1 x1", 3, 5);
    let distinct = unique_symbol(b"x1 x11", 3, 6);
    assert !qualified && !shadowed && distinct;
    let negative = literal(b"(-1 : Int)", 0, 10);
    let empty = literal(b"(- : Int)", 0, 9);
    let past = literal(b"(1 : Int)", 0, 18446744073709551615);
    assert negative && !empty && !past;
}
MKT
sed -n '/^#file files/,$p' "$work/source" >> "$work/run"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    "$work/program"
done
echo 'Matched 145 indexing and substitution goals, rejected ten mutations and ran seven assertions in both modes.'

