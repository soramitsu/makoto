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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-arms.XXXXXXXX")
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
    for name in token_bytes u_symbol balanced letters binary_kind infix call_term \
        split_statement in_header aliases alias_span option_arms common_payload \
        context_rows declared_type; do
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
test "${hash%% *}" = 962541a917a27b17a0840038cc92473060b470f9e4853519ea5e5c5a989b9d6b
for edit in 's/op >= s.len() || //' \
    '/if i > 253 { return 0; }/d' \
    '/if cursor != 0 \&\& (lo > hi/d' \
    '/if label > s.len() || s.len() - label < 3/d' \
    '/if binder > stop || stop > s.len() || b > s.len()/d' \
    '/if used > 2045/d' \
    '/if a > b || b > s.len() || first > s.len()/d' \
    's/decreases b$/decreases b - a/'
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
    let source = b"\xe2\x88\x80 (a : Int) (x : Option Int),\n  (h0 : match x with | some b0 => (a = b0) | none => True) \xe2\x86\x92\n  True";
    let mut info: [u64; 2] = [0; 2];
    let parsed = split_statement(&source, &mut info);
    assert parsed;
    let first = info[0] as usize;
    let goal = info[1] as usize;
    let mut slots: [u64; 257] = [0; 257];
    let match_at = aliases(&source, first, goal, &mut slots);
    assert match_at == first && slots[0] == 1;
    let mut arms: [u64; 8] = [0; 8];
    let opened = option_arms(&source, match_at, &slots, &mut arms);
    let option = token_bytes(&source, arms[0] as usize, b"x ");
    let binder = token_bytes(&source, arms[2] as usize, b"b0 ");
    assert opened && option && binder;
    let value = common_payload(&source, first, &arms);
    let payload = token_bytes(&source, value, b"a = b0");
    assert value > 0 && payload;
    let none = token_bytes(&source, arms[6] as usize, b"True)");
    assert none && arms[7] == arms[6] + 4;
    let broken = option_arms(b"(h0 : match x with | some b0 => (a = b0))", 0, &slots, &mut arms);
    assert !broken;
    let mut rows: [u64; 2049] = [0; 2049];
    let ok = context_rows(&source, first, goal, &mut rows);
    assert ok && rows[0] == 1;
    let invalid = context_rows(&source, goal, first, &mut rows);
    assert !invalid;
    let aliases_src = b"x y z";
    slots[0] = 9;
    slots[1] = 0;
    slots[2] = 1;
    slots[3] = 2;
    slots[4] = 3;
    slots[5] = 2;
    slots[6] = 3;
    slots[7] = 4;
    slots[8] = 5;
    let path = alias_span(&aliases_src, &slots, b"x");
    assert path == 7;
    slots[7] = 0;
    slots[8] = 1;
    let cycle = alias_span(&aliases_src, &slots, b"x");
    assert cycle == 0;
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
echo 'Matched 343 option goals, rejected eight mutations and ran ten assertions in both modes.'

