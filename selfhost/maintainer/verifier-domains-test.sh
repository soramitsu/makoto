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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-domains.XXXXXXXX")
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
    for name in scope_free replace_identifier substitute_name term_end token_bytes \
        u_symbol balanced letters literal binary_kind infix unsigned_digits \
        typed_magnitude data_field data_projection data_list data_number \
        list_range data_domain call_term select_option; do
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
test "${hash%% *}" = ffb2406a8d28dab8d08383a559a13f5641b1aa357ce5416a2336c41732e4b186
for edit in '/if size >= r as u64/d' \
    '/if index >= stop as u64/d' \
    '/if template.len() >= b - a/d' \
    's/ || b - op <= 3//' \
    's/arrow >= b || b - arrow <= 4/arrow + 4 >= b/' \
    's/comma >= b || b - comma <= 3/comma + 3 >= b/' \
    's/value >= b || b - value <= 14/value + 14 >= b/' \
    's/stop >= b || b - stop <= 4/stop + 4 >= b/' \
    's/digit > 5 {/digit > 6 {/' \
    '/invariant 0 < depth/d' \
    's/ || last - label <= 3//' \
    's/if stop - x < last - a \&\& token_bytes/if token_bytes/'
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
    let mut cells: [u64; 2] = [0; 2];
    let get = b"(Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) (1 : Int))";
    let found = data_number(&get, 0, get.len(), 16, &mut cells);
    assert found && cells[0] == 2 && cells[1] == 0;
    let past = b"(Makoto.Seq.get ([(1 : Int), (2 : Int)] : List Int) (2 : Int))";
    let missing = data_number(&past, 0, past.len(), 16, &mut cells);
    let truncated = data_number(&get, 0, get.len() - 1, 16, &mut cells);
    assert !missing && !truncated;
    let update = b"(Makoto.Seq.update (List.replicate (3 : Nat) (2 : Int)) (1 : Int) (7 : Int))";
    let bound = data_list(&update, 0, update.len(), 16, &mut cells);
    assert bound && cells[0] == 3 && cells[1] == 7;
    let size = b"(Makoto.Seq.len (Makoto.Seq.update (List.replicate (3 : Nat) (2 : Int)) (1 : Int) (7 : Int)))";
    let length = data_number(&size, 0, size.len(), 16, &mut cells);
    assert length && cells[0] == 3 && cells[1] == 0;
    let malformed = b"([(1 : Int), ] : List Int)";
    let valid = data_list(&malformed, 0, malformed.len(), 16, &mut cells);
    assert !valid;
    let order = b"((-2 : Int) < (1 : Int))";
    let yes = data_domain(&order, 0, order.len(), 16, true);
    let no = data_domain(&order, 0, order.len(), 16, false);
    let exhausted = data_domain(&order, 0, order.len(), 0, true);
    assert yes && !no && !exhausted;
    let choice = b"match (some (4 : Int)) with | some b0 => (b0 = (4 : Int)) | none => false";
    let selected = data_domain(&choice, 0, choice.len(), 16, true);
    let denied = data_domain(&choice, 0, choice.len(), 16, false);
    assert selected && !denied;
    let nothing = b"(h0 : x = (none : Option Int)) \xe2\x86\x92\n  match x with | some b0 => (b0 = (4 : Int)) | none => false";
    let mut absent: Vec<u8> = vec_new();
    let a = select_option(&nothing, 0, 37, &mut absent);
    let direct = bytes_equal(&absent, b"false");
    assert a && direct;
    let given = b"(h0 : x = (some (4 : Int))) \xe2\x86\x92\n  match x with | some b0 => (b0 = (4 : Int)) | none => false";
    let mut present: Vec<u8> = vec_new();
    let b = select_option(&given, 0, 34, &mut present);
    let substituted = bytes_equal(&present, b"((4 : Int) = (4 : Int))");
    assert b && substituted;
    let mut empty: Vec<u8> = vec_new();
    let stray = select_option(&given, 0, 35, &mut empty);
    let bad = select_option(&given, 0, given.len(), &mut empty);
    assert !stray && !bad && empty.len() == 0;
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
echo 'Matched 456 domain goals, rejected twelve mutations and ran ten assertions in both modes.'

