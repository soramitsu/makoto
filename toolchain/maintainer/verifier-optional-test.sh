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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed -n '/^pub fn put_decimal(/,/^}/p' "$here/tools/files.mkt" >> "$pkg/src/files.mkt"
sed -n '/^pub fn put_decimal(/,/^example put_decimal.*forbids true;/p' "$here/tools/files.spec.mkt" >> "$pkg/src/files.spec.mkt"
sed -n '/^pub fn out_byte(/,/^}/p; /^pub fn out_text(/,/^}/p' "$here/tools/examples.mkt" > "$pkg/src/examples.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.spec.mkt" > "$pkg/src/examples.spec.mkt"
{
    echo 'mod files;'
    echo 'mod examples;'
    echo 'use examples::out_text;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    echo 'use files::put_decimal;'
    echo 'use examples::out_byte;'
    for name in starts word group scalar shape field_index lookup fresh \
        binders literal option_value option_equal option_range cases \
        expand_term expand_arm expand record_present payload_binders \
        swap_payload payload_match payload_range payload_equal \
        payload_constraint; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/optional.mkt"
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
test "${hash%% *}" = 3e15afbe4a56d64e11a616d160d079dad172c637af38ed7ae9b5efed17fccfc4
for edit in 's/p + token.len() <= s.len()/p + token.len() < s.len()/' \
    's/ensures start <= result/ensures start < result/' \
    '/invariant 0 < n/d' \
    's/if n >= 16/if n > 255/' \
    's/ctx.len() < 17/ctx.len() < 16/' \
    's/ctx.len() < 20/ctx.len() < 19/' \
    's/if limit - i < 2/if limit - i < 1/' \
    's/i > 254/i > 255/' \
    '/if p > s.len() || width > s.len() - p/d' \
    's/ || item > 16//' \
    's/limit - p > 15/limit - p > 1/' \
    's/ || ctx\[0\] > ctx.len() as u64//' \
    's/n >= 128/n > 128/' \
    's/if limit > s.len() || first >= limit/if first >= limit/'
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
    let mut ctx: [u64; 256] = [0; 256];
    let mut rendered: Vec<u8> = vec_new();
    let stmt = b"\xe2\x88\x80 (x : Option Int),\n  match x with | some b0_y => (b0_y = (7 : Int)) | none => (true)";
    let begin = binders(&stmt, b"", &mut ctx, &mut rendered);
    let done = expand(&stmt, b"", &ctx, begin, &mut rendered);
    let same = bytes_equal(&rendered, b"\xe2\x88\x80 (w20_0 : Bool) (w20_1 : Int),\n  ((w20_0 = true) \xe2\x86\x92 (w20_1 = (7 : Int))) \xe2\x88\xa7 ((w20_0 = false) \xe2\x86\x92 (true))");
    assert begin != 0 && done && same;
    let mut dup: Vec<u8> = vec_new();
    let repeated = binders(b"\xe2\x88\x80 (x : Option Int) (x : Int),\n  true", b"", &mut ctx, &mut dup);
    let reserved = binders(b"\xe2\x88\x80 (w20_1 : Int),\n  true", b"", &mut ctx, &mut dup);
    assert repeated == 0 && reserved == 0;
    let mut none: Vec<u8> = vec_new();
    let empty = option_equal(b"(none : Option Int)", &ctx, 20, 0, &mut none);
    let absent = bytes_equal(&none, b"w20_0 = false");
    assert empty == 19 && absent;
    let mut some: Vec<u8> = vec_new();
    let literal_end = option_equal(b"(some (7 : Int))", &ctx, 20, 0, &mut some);
    let present = bytes_equal(&some, b"(w20_0 = true) \xe2\x88\xa7 (w20_1 = (7 : Int))");
    assert literal_end != 0 && present;
    let mut invalid: Vec<u8> = vec_new();
    let invalid_end = option_equal(b"(some (7 : Int)", &ctx, 20, 0, &mut invalid);
    assert invalid_end == 0 && invalid.len() == 0;
    let defs = b"structure m_rec.T_R where\n  f_count : Int\nderiving DecidableEq\ninstance : Inhabited MakotoPkg.m_rec.T_R where";
    let mut desc: [u64; 256] = [0; 256];
    let declared = shape(&defs, &mut desc);
    let mut field: Vec<u8> = vec_new();
    let text = b"(({ f_count := (42 : Int) } : MakotoPkg.m_rec.T_R).f_count)";
    let stop = literal(&text, &defs, &desc, 0, 0, &mut field);
    let projection = bytes_equal(&field, b"(42 : Int)");
    assert declared && stop == text.len() && projection;
    let mut bad: Vec<u8> = vec_new();
    let unknown = literal(b"(({ f_count := (42 : Int) } : MakotoPkg.m_rec.T_R).f_other)", &defs, &desc, 0, 0, &mut bad);
    let short = literal(&text, &defs, &desc, text.len(), 0, &mut bad);
    assert unknown == 0 && short == 0 && bad.len() == 0;
    let ty = b"MakotoPkg.m_rec.T_R";
    let record = b"\xe2\x88\x80 (v : Option MakotoPkg.m_rec.T_R),\n  (Option.isSome v) = true";
    let mut tags: [u64; 128] = [0; 128];
    let mut plain: Vec<u8> = vec_new();
    let body = payload_binders(&record, &ty, &mut tags, &mut plain);
    let encoded = payload_constraint(&record, &ty, &tags, body, record.len(), &mut plain);
    let expected = bytes_equal(&plain, b"\xe2\x88\x80 (v : Bool) (x990_v : MakotoPkg.m_rec.T_R),\n  v = true");
    assert body != 0 && encoded && expected;
    let mut scratch: Vec<u8> = vec_new();
    let incomplete = payload_constraint(&record, &ty, &tags, body, record.len() - 1, &mut scratch);
    let beyond = payload_constraint(&record, &ty, &tags, body, record.len() + 1, &mut scratch);
    assert !incomplete && !beyond && scratch.len() == 0;
    let mut broken: [u64; 1] = [255; 1];
    let pos = lookup(&record, &broken, 5);
    let missing = record_present(&record, &broken, 5);
    assert pos == 0 && !missing;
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
echo 'Matched 443 optional goals, rejected 14 mutations and ran ten assertions in both modes.'


