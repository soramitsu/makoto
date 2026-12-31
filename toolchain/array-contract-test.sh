#!/bin/sh
# Repeat counts are not clause terminators. Both element type and
# width matter when an array result is compared with a literal.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-repeated-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'EOF'
mod arrays;
fn main() {
    let a: [u8; 8] = arrays::zero();
    let j: [u8; 2] = [0u8, 1];
    assert arrays::first(&a, &j) == 0;
}
#file arrays
pub fn zero() -> [u8; 8] { [0u8; 8] }
pub fn first(a: &[u8; 8], j: &[u8; 2]) -> u8 { a[j[0] as usize] }
#spec arrays
pub fn zero() -> [u8; 8] ensures result == [0u8; 8];
pub fn first(a: &[u8; 8], j: &[u8; 2]) -> u8
    requires j[0] < 8
    ensures result == a[j[0] as usize];
EOF
build() {
    "$1" < "$2" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/code.c" -o "$tmp/program"
}
for tool in "$seed" "$checked"; do
    build "$tool" "$tmp/input"
    "$tmp/program"
done
trap_case() {
    sed "$1" "$tmp/input" > "$tmp/edit"
    build "$checked" "$tmp/edit"
    rc=0
    "$tmp/program" 2> "$tmp/message" || rc=$?
    [ "$rc" = 101 ]
    grep -q 'Makoto runtime check failed' "$tmp/message"
}
trap_case 's/result == \[0u8; 8\]/result == [1u8; 8]/'
trap_case 's/result == a\[j\[0\] as usize\]/result != a[j[0] as usize]/'
for edit in 's/result == \[0u8; 8\]/result == [0u8; 7]/' \
    's/result == \[0u8; 8\]/result == [0u64; 8]/' \
    's/result == \[0u8; 8\]/result == [0u8; 8; 8]/' \
    's/result == \[0u8; 8\]/result == [0u8; 8 uses io]/' \
    's/result == \[0u8; 8\]/result == [0u8; 8; fn omitted()]/' \
    's/result == a\[j\[0\]/result == a[j[0/'; do
    sed "$edit" "$tmp/input" > "$tmp/edit"
    if cmp -s "$tmp/edit" "$tmp/input"; then exit 1; fi
    rc=0
    "$checked" < "$tmp/edit" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    if [ "$rc" != 1 ]; then echo "Unexpected status $rc for $edit" >&2; exit 1; fi
done
echo 'Repeated array contracts and nested indexes passed two traps and six refusal cases.'
