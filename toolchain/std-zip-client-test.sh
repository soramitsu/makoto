#!/bin/sh
# Exercise library functions from a client in addition to example proposals.
# Arguments are the package source driver and one or more compiler seeds.
set -eu
[ "$#" -ge 2 ] || exit 2
driver=$1
shift
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-pattern-client.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir -p "$tmp/pkg/src"
cat > "$tmp/pkg/Kamotsu.toml" <<'TOML'
[package]
name = "zip_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
TOML
cat > "$tmp/pkg/src/main.mkt" <<'MKT'
use std::zip::directory;
use std::zip::member;
fn inspect(data: &[u8]) -> Option<usize> uses alloc {
    let dir = directory(&data)?;
    if dir.names.len() != 1 || dir.entries.len() != 1 { return None; }
    let entry = member(&dir, &data, b"a")?;
    if entry.start != 31 || entry.end != 34 || entry.size != 3 { return None; }
    if entry.method != 0 || entry.crc != 0x352441c2 { return None; }
    if entry.end > data.len() || data[entry.start] != 97 { return None; }
    Some(entry.end)
}
fn count(data: &[u8]) -> Option<usize> uses alloc {
    let dir = directory(&data)?;
    Some(dir.entries.len())
}
fn main() uses alloc {
    let end = match inspect(b"\x50\x4b\x03\x04\x14\x00\x00\x00\x00\x00\x00\x00\x21\x00\xc2\x41\x24\x35\x03\x00\x00\x00\x03\x00\x00\x00\x01\x00\x00\x00\x61\x61\x62\x63\x50\x4b\x01\x02\x14\x00\x14\x00\x00\x00\x00\x00\x00\x00\x21\x00\xc2\x41\x24\x35\x03\x00\x00\x00\x03\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x61\x50\x4b\x05\x06\x00\x00\x00\x00\x01\x00\x01\x00\x2f\x00\x00\x00\x22\x00\x00\x00\x00\x00") { Some(n) => n == 34, None => false, };
    let empty = match count(b"PK\x05\x06\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0") { Some(n) => n == 0, None => false, };
    let bad = match count(b"\x50\x4b\x03\x04\x14\x00\x00\x00\x00\x00\x00\x00\x21\x00\xc2\x41\x24\x35\x03\x00\x00\x00\x03\x00\x00\x00\x01\x00\x00\x00\x61\x61\x62\x63\x50\x4b\x01\x02\x14\x00\x14\x00\x00\x00\x00\x00\x00\x00\x21\x00\xc2\x41\x24\x35\x03\x00\x00\x00\x03\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x62\x50\x4b\x05\x06\x00\x00\x00\x00\x01\x00\x01\x00\x2f\x00\x00\x00\x22\x00\x00\x00\x00\x00") { Some(n) => false, None => true, };
    let short = match count(b"PK\x05\x06") { Some(n) => false, None => true, };
    assert end && empty && bad && short;
}
MKT
build() {
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
"$driver" source "$tmp/pkg" > "$tmp/input"
for tool do
    "$tool" < "$tmp/input" > "$tmp/out.c"
    build
    "$tmp/out"
done
printf 'std::zip client passed.\n'

