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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ranges.XXXXXXXX")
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
    for name in equal_spans append_span token_bytes u_symbol balanced letters \
        call_term split_statement in_header context_rows context_find \
        declared_type ground_argument; do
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
test "${hash%% *}" = 11e09ae676ac82d2e9706f70b5705b3544bf1ace1c7c74f91487ed4194b639a0
for edit in 's/l > r || r > a.len() || //' \
    '/if start > stop || stop > s.len()/d' \
    '/if used > 2045/d' \
    '/if i > 2045/d' \
    '/if l >= r || r > s.len()/d' \
    's/ \&\& r - l > 16//' \
    '/invariant found == 0/d' \
    '/if a > b || b > s.len() || used > 2049/d'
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
    let code = b"abcde";
    let matched = equal_spans(&code, 1, 4, b"bcd", 0, 3);
    let inverted = equal_spans(&code, 3, 1, &code, 0, 2);
    let past = equal_spans(&code, 1, 4, &code, 3, 6);
    assert matched && !inverted && !past;
    let mut text: Vec<u8> = vec_new();
    let ok = append_span(&mut text, &code, 1, 4);
    let invalid = append_span(&mut text, &code, 4, 3);
    let empty = append_span(&mut text, &code, 5, 5);
    let beyond = append_span(&mut text, &code, 5, 18446744073709551615);
    let unchanged = bytes_equal(&text, b"bcd");
    assert ok && !invalid && empty && !beyond && unchanged;
    let term = b"\xe2\x88\x80 (x : Int),\n  (h0 : x = 42) \xe2\x86\x92\n  x = 42";
    let mut info: [u64; 2] = [0; 2];
    let good = split_statement(&term, &mut info);
    let mut rows: [u64; 2049] = [0; 2049];
    let indexed = context_rows(&term, info[0] as usize, info[1] as usize, &mut rows);
    assert good && indexed && rows[0] == 5;
    let start = info[1] as usize;
    let entry = context_find(&term, &rows, start, start + 1, false);
    let rhs = equal_spans(&term, rows[3] as usize, rows[4] as usize, b"42", 0, 2);
    assert entry == 1 && rhs;
    let missing = context_find(&term, &rows, start, start + 1, true);
    assert missing == 0;
    rows[0] = 2050;
    let malformed = context_find(&term, &rows, start, start + 1, false);
    assert malformed == 0;
    let field = ground_argument(b"(x).f_age", 0);
    let absent = ground_argument(b"(x).f_age", 10);
    assert field == 9 && absent == 0;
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
echo 'Matched 215 range and context goals, rejected eight mutations and ran seven assertions in both modes.'

