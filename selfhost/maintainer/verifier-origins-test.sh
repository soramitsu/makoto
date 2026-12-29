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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-origins.XXXXXXXX")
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
    for name in token_bytes balanced letters context_find declared_type option_declared \
        transport_name rounds_origin encoded_digits declaration_start; do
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
test "${hash%% *}" = 7eda55ee3a4abb75adfd461373bed53a01984f8fed4b8f01d77bdf1be83f3a67
for edit in '/if dst.len() >= vec_capacity/d' \
    's/dst.len() >= vec_capacity/dst.len() > vec_capacity/' \
    '/if width >= s.len() - at - 4/d' \
    's/if at == 0 || at >= s.len() || s.len() - at <= 4/if at == 0/' \
    's/ || name >= end || end > s.len()//' \
    '/if i > 2045/d' \
    '/if l >= r || r > s.len()/d' \
    's/ \&\& r - l > 16//' \
    '/invariant found == 0/d' \
    's/at == 0 || a > b/at == 0/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::' "$work/err"
done
for edit in 's/vec_capacity(\&dst)/vec_capacity(\&rest)/' \
    's/vec_capacity(\&dst)/vec_capacity(\&mut dst)/' \
    's/vec_capacity(\&dst)/vec_capacity(\&dst, 1)/' \
    's/vec_capacity(\&dst)/vec_capacity(\&unknown)/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot translate body main::encoded_digits' "$work/err"
done
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn main() uses alloc {
    let context = b"\xe2\x88\x80 (x0_a : Int) (x1_b : Int),\n  x1_b = x0_a";
    let mut rows: [u64; 2049] = [0; 2049];
    rows[0] = 5;
    rows[1] = 33;
    rows[2] = 37;
    rows[3] = 40;
    rows[4] = 44;
    let resolved = rounds_origin(&context, 33, &rows, 33, b"Int");
    let wrong_type = rounds_origin(&context, 33, &rows, 33, b"Bool");
    let invalid = rounds_origin(&context, 33, &rows, 18446744073709551615, b"Int");
    assert resolved == 40 && wrong_type == 0 && invalid == 0;
    rows[0] = 9;
    rows[5] = 40;
    rows[6] = 44;
    rows[7] = 33;
    rows[8] = 37;
    let cycle = rounds_origin(&context, 33, &rows, 33, b"Int");
    assert cycle == 0;
    let decl = declaration_start(&context, 4, 40, 44);
    let past = declaration_start(&context, 41, 40, 44);
    let inverted = declaration_start(&context, 4, 44, 40);
    let overflow = declaration_start(&context, 18446744073709551615, 40, 44);
    assert decl == 12 && past == 0 && inverted == 0 && overflow == 0;
    let mut digits: Vec<u8> = vec_new();
    let zero = encoded_digits(0, true, &mut digits);
    let short = encoded_digits(127, true, &mut digits);
    let high = encoded_digits(128, true, &mut digits);
    let matched = bytes_equal(&digits, b"\x00\x7f\x80\x01");
    assert zero && short && high && matched;
    let mut wide: Vec<u8> = vec_new();
    let longest = encoded_digits(18446744073709551615, true, &mut wide);
    let exact = bytes_equal(&wide, b"\xff\xff\xff\xff\xff\xff\xff\xff\xff\x01");
    assert longest && exact;
    let mut fixed: Vec<u8> = vec_new();
    let full = encoded_digits(578437695752307201, false, &mut fixed);
    let order = bytes_equal(&fixed, b"\x01\x02\x03\x04\x05\x06\x07\x08");
    assert full && order;
    let capacity = vec_capacity(&fixed);
    assert capacity >= 8;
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
echo 'Matched 159 origin and digit goals, rejected ten mutations and four malformed calls and ran seven assertions in both modes.'

