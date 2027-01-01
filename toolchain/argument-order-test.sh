#!/bin/sh
# Complete statement archive from the corresponding verified S0 release.
# Ofuda 7e41db90f02995c7c29814fabd4df046f79141edafe143f0cab996f615c70044
# Nested subslices must snapshot an earlier local. An explicit borrowed
# argument, an existing temporary and a literal need no such snapshot.
set -eu
derive=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-argument.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'EOF'
mod comparison;
fn main() {}

#file comparison
fn width(data: &[u64], fallback: usize) -> usize {
    if data.len() == 0 { return fallback; }
    return data.len();
}
fn equal(x: usize, y: usize) -> bool { x == y }
fn borrowed(x: usize, data: &[u64]) -> bool { x == data.len() }
pub fn identity(x: usize) -> usize { x }
fn nested(x: usize) -> bool {
    let a: [u64; 1] = [0; 1];
    if equal(x, width(&a[0..0], x)) { return true; }
    false
}
fn guarded(x: usize) -> bool {
    let a: [u64; 1] = [0; 1];
    if x < 2 && equal(x, width(&a[0..0], x)) { return true; }
    false
}
fn temporary(x: usize) -> bool {
    let a: [u64; 1] = [0; 1];
    if equal(identity(x), width(&a[0..0], x)) { return true; }
    false
}
fn reversed(x: usize) -> bool {
    let a: [u64; 1] = [0; 1];
    if equal(width(&a[0..0], x), x) { return true; }
    false
}
fn explicit(x: usize) -> bool {
    let a: [u64; 1] = [0; 1];
    if borrowed(x, &a[0..0]) { return true; }
    false
}
fn literal(x: usize) -> bool {
    let a: [u64; 1] = [0; 1];
    if equal(0, width(&a[0..0], x)) { return true; }
    false
}

#spec comparison
pub fn identity(x: usize) -> usize ensures result == x;
example identity(0) admits 0;
example identity(2) forbids 1;
EOF
"$derive" inventory "$tmp/input" > "$tmp/archive"
[ "$(wc -c < "$tmp/archive")" -eq 7193 ]
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/archive")
else
    digest=$(shasum -a 256 < "$tmp/archive")
fi
[ "${digest%% *}" = de0ab1243a17a99c6bcb7d67fe97f8027a98adbaa943362d2fedc9804de3c261 ]
sed 's/equal(x, width(/equal(identity(x), width(/' "$tmp/input" > "$tmp/other"
"$derive" inventory "$tmp/other" > "$tmp/new"
if cmp -s "$tmp/new" "$tmp/archive"; then exit 1; fi
# The original one-element array cannot supply two elements. Check a
# false bounds proposition before emitting any inventory.
sed 's/a\[0\.\.0\]/a[0..2]/' "$tmp/input" > "$tmp/false"
code=0
"$derive" inventory "$tmp/false" > "$tmp/output" 2> "$tmp/log" || code=$?
[ "$code" = 1 ] && [ ! -s "$tmp/output" ] || exit 1
echo 'Argument order, all 17 statements, changed call and false slice bounds passed.'
