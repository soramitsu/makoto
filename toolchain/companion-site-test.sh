#!/bin/sh
# Preserve the actual declaration location across companion frames.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-companion-site.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/good" <<'MKT'
mod first;
mod second;
fn main() {
    let n = first::keep(12);
    let m = second::copy(n);
    assert m == 12;
}
#file first
pub fn keep(n: u64) -> u64 { n }
#file second
pub fn copy(n: u64) -> u64 { n }
#spec first
pub fn keep(n: u64) -> u64 ensures result == n;
#spec second
spec fn value(n: u64) -> int { n as int }
pub fn copy(n: u64) -> u64 ensures result == value(n);
example copy(12) admits 12;
example copy(12) forbids 0;
MKT
reject() {
    sed "$1" "$tmp/good" > "$tmp/bad"
    status=0
    "$tool" < "$tmp/bad" > "$tmp/out" 2> "$tmp/log" || status=$?
    if [ "$status" != 1 ] || ! grep -Fq "unsupported or invalid source near: $2" "$tmp/log"; then
        cat "$tmp/log" >&2
        echo "Expected rejection at $2" >&2
        exit 1
    fi
}
for tool in "$seed" "$checked"; do
    "$tool" < "$tmp/good" > "$tmp/out"
    reject 's/n as int/unknown_name/' 'spec fn value'
    reject 's/pub fn copy(n: u64) -> u64 ensures/pub fn absent(n: u64) -> u64 ensures/' 'pub fn absent'
    reject 's/admi[t]s 12/INVALID 12/' 'example copy'
    reject 's/{ n as int }/{ peer(n) } spec fn peer(n: u64) -> int { value(n) }/' 'value(n: u64)'
done
echo 'Companion diagnostics located three bad declarations and a blocked model in both modes.'
