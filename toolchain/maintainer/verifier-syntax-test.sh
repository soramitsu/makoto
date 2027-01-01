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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-syntax.XXXXXXXX")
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
    for name in stop_record scope_free token_bytes u_symbol balanced letters call_term split_statement; do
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
test "${hash%% *}" = 78c5f5751a57d87e1d4659d8bf5b00d2ec7d3b7e2b4d085b876f6957877f6f47
for edit in '/invariant start <= p$/d' \
    's/s.len() - p >= 3 \&\& //' \
    '/invariant 0 < depth/d' \
    '/invariant start < i /d' \
    '/invariant start <= i$/d' \
    '/invariant i < p /d' \
    '/if q <= p /d' \
    's/return out\[0\] <= out\[1\] \&\& out\[1\] < s.len() as u64/return p < s.len()/'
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
    let mut info: [u64; 2] = [0; 2];
    let term = b"\xe2\x88\x80 (x : Int),\n  (h0 : x > 0) \xe2\x86\x92\n  x > 0";
    let good = split_statement(&term, &mut info);
    assert good && info[0] < info[1] && info[1] + 5 == term.len() as u64;
    let no_premise = split_statement(b"\xe2\x88\x80 (x : Int),\n  x > 0", &mut info);
    assert no_premise && info[0] == info[1];
    let incomplete = split_statement(b"\xe2\x88\x80 (x : Int),\n  ", &mut info);
    let bad = split_statement(b"\xe2\x88\x80 (x : Int),\n  (h0 : x > 0) ->\n  x > 0", &mut info);
    assert !incomplete && !bad;
    let short = u_symbol(b"\xe2\x88", 0, 136, 128);
    let far = u_symbol(&term, 18446744073709551615, 136, 128);
    assert !short && !far;
    let valid = balanced(b"((a)(b))!", 0);
    let missing = balanced(b"(a(b)", 0);
    assert valid == 8 && missing == 0;
    let local = call_term(b"name.field + 2", 0);
    let empty = call_term(b"name.", 0);
    assert local == 10 && empty == 0;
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
echo 'Matched 130 statement parser goals, rejected eight mutations and ran six assertions in both modes.'

