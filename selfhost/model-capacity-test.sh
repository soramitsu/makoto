#!/bin/sh
# A library specification can define capacity on integers. Other
# modules still see the vector observer, including in old expressions.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-capacity.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'EOF'
mod digits;
mod output;
fn main() uses alloc {
    assert digits::limit() == 16;
    let mut out: Vec<u8> = vec_new();
    output::preserve(&mut out);
}
#file digits
pub fn limit() -> u8 { 16 }
#file output
pub fn preserve(out: &mut Vec<u8>) {}
#spec digits
pub spec fn capacity(radix: int, n: int) -> int
    requires radix > 0 && n >= 0
    decreases n
{
    if n == 0 { 1 } else { radix * capacity(radix, n - 1) }
}
pub fn limit() -> u8 ensures result as int == capacity(2, 4);
#spec output
pub fn preserve(out: &mut Vec<u8>)
    ensures capacity(out) == capacity(old(out));
EOF
for tool in "$1" "$2"; do
    "$tool" < "$tmp/input" > "$tmp/client.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/client.c" -o "$tmp/client"
    "$tmp/client"
done
for edit in 's/capacity(2, 4)/capacity(2)/' 's/capacity(out)/capacity(2, 4)/'; do
    sed "$edit" "$tmp/input" > "$tmp/invalid"
    code=0
    "$2" < "$tmp/invalid" > "$tmp/invalid.c" 2> "$tmp/error" || code=$?
    [ "$code" = 1 ]
done
echo 'Recursive integer capacity and vector capacity resolved in their declaring modules.'
