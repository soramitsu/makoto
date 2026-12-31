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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-data.XXXXXXXX")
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
    for name in scope_free replace_identifier substitute_name token_bytes u_symbol \
        balanced letters literal data_declarations unfold_data unsigned_digits \
        typed_magnitude data_field data_projection; do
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
test "${hash%% *}" = 26cd5e94245598776e7235bde5c90e814828d8acb19cf6df64eb3441ff899e38
for edit in '/invariant i <= end/d' \
    '/if n > 251/d' \
    '/if n > 252/d' \
    '/if begin > s.len() || width > s.len() - begin/d' \
    '/invariant start <= p .*p <= s.len()/d' \
    's/ || w > defs.len()//' \
    's/ || b > defs.len()//' \
    's/ || b - a < 9//' \
    's/digit > 5 {/digit > 6 {/' \
    '/invariant 0 < depth/d'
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
    let mut number: [u64; 2] = [0; 2];
    let upper = unsigned_digits(b"18446744073709551615", 0, 20, &mut number);
    assert upper && number[0] == 18446744073709551615 && number[1] == 0;
    let overflow = unsigned_digits(b"18446744073709551616", 0, 20, &mut number);
    let leading = unsigned_digits(b"28446744073709551615", 0, 20, &mut number);
    let malformed = unsigned_digits(b"1a", 0, 2, &mut number);
    assert !overflow && !leading && !malformed;
    let negative = typed_magnitude(b"(-42 : Int)", 0, 11, &mut number);
    assert negative && number[0] == 42 && number[1] == 1;
    let zero = typed_magnitude(b"(-0 : Int)", 0, 10, &mut number);
    let empty = typed_magnitude(b"(- : Int)", 0, 9, &mut number);
    assert !zero && !empty;
    let value = b"({ f_a := true, f_b := (1 : Int) } : MakotoPkg.m_rec.T_R)";
    let mut span: [u64; 2] = [0; 2];
    let field = data_field(&value, 0, value.len(), b"f_b", &mut span);
    let exact = bytes_equal(&value[span[0] as usize..span[1] as usize], b"(1 : Int)");
    assert field && exact;
    let duplicate = b"({ f_x := true, f_x := false } : MakotoPkg.m_rec.T_R)";
    let ambiguous = data_field(&duplicate, 0, duplicate.len(), b"f_x", &mut span);
    let absent = data_field(&value, 0, value.len(), b"f_x", &mut span);
    assert !ambiguous && !absent;
    let access = b"(({ f_a := true, f_b := (1 : Int) } : MakotoPkg.m_rec.T_R).f_a)";
    let projection = data_projection(&access, 0, access.len(), &mut span);
    let match_value = bytes_equal(&access[span[0] as usize..span[1] as usize], b"true");
    assert projection && match_value;
    let code = b"def m_rec.sf_new (arg : Bool) : MakotoPkg.m_rec.T_R :=\n  ({ f_a := arg } : MakotoPkg.m_rec.T_R)\n";
    let mut dst: Vec<u8> = vec_new();
    let expanded = unfold_data(b"(MakotoPkg.m_rec.sf_new true)", &code, &mut dst);
    let contents = bytes_equal(&dst, b"({ f_a := true } : MakotoPkg.m_rec.T_R)");
    assert expanded && contents;
    let mut unchanged: Vec<u8> = vec_new();
    let prefix = unfold_data(b"(MakotoPkg.m_rec.sf_newer true)", &code, &mut unchanged);
    assert !prefix && unchanged.len() == 0;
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
echo 'Matched 226 data goals, rejected ten mutations and ran nine assertions in both modes.'

