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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-limits.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed -n '/^pub fn out_byte(/,/^}/p; /^pub fn out_text(/,/^}/p' "$here/tools/examples.mkt" > "$pkg/src/examples.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.spec.mkt" > "$pkg/src/examples.spec.mkt"
{
    echo 'mod files;'
    echo 'mod examples;'
    echo 'use examples::out_text;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in equal_spans token_bytes u_symbol balanced letters case_definition \
        empty_carrier ground_space ground_copy ground_finish ground_scalar \
        ground_prop ground_sorted ground_lookup ground_bind \
        ground_definition ground_key ground_cached ground_save \
        ground_separator ground_field ground_binary ground_pow \
        ground_structure ground_measure ground_comparison wide_add \
        wide_product wide_operation wide_tag ranged_repeat ranged_read \
        width_bound; do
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
test "${hash%% *}" = a06ed3d9cc77b851686baf5541b5642493393985ba406b2aec2014c49ca2227a
for edit in 's/value > 49150/value > 65534/' \
    's/if p >= 49149/if p >= 65535/' \
    '/if at > args || args > 49152 || cached/d' \
    '/if i >= args || i - at >= 65535 - cached/d' \
    's/if at > 65531 || a\[at + 1\]/if a[at + 1]/' \
    's/if stop - p <= 2/if stop - p == 1/' \
    '/if at > 65532 || right > 65532/d' \
    '/if x > 18446744073709551615u64 \/ y/d' \
    '/if value > 9223372036854775807/d' \
    's/v == 0 || v > 65532 ||/v == 0 ||/' \
    's/left > 65533 || right > 65533 || //' \
    '/if size_l > 65535 - left/d' \
    's/if args < 2 || two > 65532 ||/if args < 2 ||/' \
    's/if args != 3 || three > 65532 ||/if args != 3 ||/' \
    's/while value >= radix \&\& size < 64/while value >= radix/'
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
    let mut a: [u64; 65535] = [0; 65535];
    a[12] = 1;
    a[21] = 10;
    a[23] = 1;
    let integer = ground_sorted(b"Option Int", 0, 10, &a, 20);
    let mismatch = ground_sorted(b"Option Bool", 0, 11, &a, 20);
    assert integer && !mismatch;
    a[23] = 3;
    a[24] = 7;
    a[25] = 10;
    let record = ground_sorted(b"Option Foo", 0, 10, &a, 20);
    a[23] = 10;
    let nested = ground_sorted(b"Option Option Int", 0, 17, &a, 20);
    assert record && !nested;
    a[0] = 20;
    a[6] = 49152;
    let pushed = ground_bind(b"x0_n", 0, 0, 4, &mut a);
    let number = ground_scalar(&mut a, 23, 1, 7);
    let lifted = ground_measure(b"x0_n", 0, 4, 20, &a);
    assert pushed && number && lifted == 7;
    let result_word = ground_scalar(&mut a, 26, 1, 44);
    let saved = ground_save(&mut a, 71, 20, 26);
    let hit = ground_cached(&a, 71, 20, 26);
    assert result_word && saved && hit == 49161 && a[49163] == 44;
    a[25] = 9;
    let miss = ground_cached(&a, 71, 20, 26);
    assert miss == 0;
    let lhs = ground_scalar(&mut a, 20, 1, 4294967295);
    let rhs = ground_scalar(&mut a, 23, 1, 4294967297);
    let product = ground_binary(b" * ", 0, &mut a, 20, 23);
    assert lhs && rhs && product && a[22] == 18446744073709551615;
    let overflow = ground_binary(b" * ", 0, &mut a, 20, 23);
    a[25] = 0;
    let div = ground_binary(b" / ", 0, &mut a, 20, 23);
    let zero = ground_binary(b" * ", 0, &mut a, 20, 23);
    assert !overflow && !div && zero && a[22] == 0;
    let power = ground_pow(63);
    let high = ground_pow(64);
    let width = width_bound(2);
    let digits = width_bound(10);
    assert power == 9223372036854775808 && high == 0 && width == 64 && digits == 20;
    let large = ranged_repeat(&mut a, 20, 65535, 12);
    let index = ground_scalar(&mut a, 24, 1, 65534);
    let get = ranged_read(b"Makoto.Seq.get", 20, 24, 0, 2, &mut a);
    assert large && index && get && a[22] == 12;
    let bad = ranged_read(b"Makoto.Seq.get", 20, 65533, 0, 2, &mut a);
    assert !bad;
    a[20] = 9;
    a[21] = 3;
    a[22] = 0;
    a[23] = 1;
    a[24] = 1;
    a[25] = 2;
    let payload = ground_scalar(&mut a, 26, 1, 37);
    let copied = ground_copy(&mut a, 32, 20, 9);
    let same = ground_comparison(b"Xf", &a, 20, 32, 2);
    let short = ground_comparison(b"Xf", &a, 20, 32, 1);
    assert payload && copied && same == 2 && short == 0;
    a[40] = 72;
    let distinct = ground_comparison(b"Xf", &a, 20, 32, 2);
    a[32] = 65535;
    let malformed = ground_comparison(b"Xf", &a, 20, 32, 2);
    assert distinct == 1 && malformed == 0;
    let missing = ground_field(b"Xf", &mut a, 20, b"x");
    let found = ground_field(b"Xf", &mut a, 20, b"f");
    assert !missing && found && a[0] == 23 && a[22] == 37;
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
echo 'Matched 797 limits statements. Rejected fifteen mutations and checked thirteen evaluator cases in both compiler modes.'

