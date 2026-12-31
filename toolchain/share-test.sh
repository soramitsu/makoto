#!/bin/sh
# The producer receives only reachable functions, with original bodies,
# declarations and examples. Compare the exact files before compiling them.
set -eu
selector=${1:?expected select-rules}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-share.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
source_file=$work/original.mkt
spec=$work/original.spec.mkt
cat > "$source_file" <<'SRC'
use files::bytes_equal;
fn leaf() -> bool { return true; }
fn unused() -> bool { return false; }
pub fn check() -> bool {
    // unused() and } cannot close this group.
    return helper() && bytes_equal(b"unused()", b"unused()");
}
pub fn unrelated() -> bool { return false; }
fn helper() -> bool { return leaf(); }
SRC
cat > "$spec" <<'SPEC'
pub fn unrelated() -> bool;
example unrelated() admits false;
pub fn check() -> bool
    ensures result;
example check() admits true;
example check() forbids false;
SPEC
cat > "$work/selected.mkt" <<'SRC'
use files::bytes_equal;
fn leaf() -> bool { return true; }
pub fn check() -> bool {
    // unused() and } cannot close this group.
    return helper() && bytes_equal(b"unused()", b"unused()");
}
fn helper() -> bool { return leaf(); }
SRC
cat > "$work/selected.spec.mkt" <<'SPEC'
pub fn check() -> bool
    ensures result;

example check() admits true;
example check() forbids false;
SPEC
"$selector" "$source_file" --implementation check > "$work/impl"
"$selector" "$source_file" "$spec" check > "$work/spec"
cmp "$work/impl" "$work/selected.mkt"
cmp "$work/spec" "$work/selected.spec.mkt"
reject() {
    rc=0
    "$selector" "$@" > "$work/refused" || rc=$?
    [ "$rc" = 1 ] && [ ! -s "$work/refused" ] || exit 1
}
reject "$source_file" --implementation leaf
reject "$source_file" --implementation check check
reject "$source_file" --implementation missing
printf 'pub fn extra() -> bool { return false;\n' >> "$source_file"
reject "$source_file" --implementation check
: > "$work/missing"
reject "$work/selected.mkt" "$work/missing" check
cat "$work/selected.spec.mkt" "$work/selected.spec.mkt" > "$work/duplicate"
reject "$work/selected.mkt" "$work/duplicate" check
printf 'fn leaf() -> bool { return false; }\n' >> "$work/selected.mkt"
reject "$work/selected.mkt" --implementation check
echo 'Matched projected rule bodies, contracts and examples and rejected ambiguous or incomplete selections.'
