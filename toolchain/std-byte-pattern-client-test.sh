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
name = "byte_pattern_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
TOML
cat > "$tmp/pkg/src/main.mkt" <<'MKT'
use std::byte_pattern::search;
use std::byte_pattern::all;
use std::byte_pattern::Hit;
fn captured(hit: &Hit) -> bool {
    hit.captures.len() == 1 && hit.captures[0].len() == 1 && hit.captures[0][0] == 50
}
fn inspect() -> Option<bool> uses alloc {
    let first = search(b"z a=2;a=7", b"a=@d@", 0)?;
    if first.start != 2 || first.end != 5 || first.captures.len() != 1 { return Some(false); }
    if !captured(&first) { return Some(false); }
    let matches = all(b"z a=2;a=7", b"a=@d@")?;
    if matches.len() != 2 || matches[0].start != 2 || matches[0].end != 5 { return Some(false); }
    if matches[1].start != 6 || matches[1].end != 9 { return Some(false); }
    let empty = all(b"none", b"a=@d@")?;
    Some(empty.len() == 0)
}
fn invalid() -> Option<usize> uses alloc {
    let bad = all(b"abc", b"@")?;
    Some(bad.len())
}
fn main() uses alloc {
    let ok = match inspect() { Some(yes) => yes, None => false, };
    let rejected = match invalid() { Some(n) => false, None => true, };
    assert ok && rejected;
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
printf 'std::byte_pattern client passed.\n'

