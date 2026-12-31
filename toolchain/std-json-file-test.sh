#!/bin/sh
# Exercise new standard library exports through packages resolved by the
# supplied source driver. CLIENTS may select one or more of the modules.
set -eu
[ "$#" -ge 2 ] || exit 2
driver=$1
shift
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-followup-clients.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# Set LOCAL_STD to resolve the selected module from that source directory.
# This also works with a driver which predates the new export. The module
# body and its companion specification are both copied without edits.
tmp=$(cd "$tmp" && pwd -P)
t=$tmp
build() {
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${CHECK_EXAMPLES:-0}" = 1 ]; then
        count=$(grep -c '^example ' "$tmp/input")
        emitted=$(grep -c '^m_bool admitted=1;' "$tmp/out.c" || true)
        [ "$count" = "$emitted" ] || {
            printf 'std::%s emitted %s of %s examples.\n' "$f" "$emitted" "$count" >&2
            exit 1
        }
        set -- "$@" -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    fi
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
for f in ${CLIENTS:-json_file};do
    pkg=$tmp/probes/$f
    mkdir -p "$pkg/src"
    cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "followup_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
fs = true
TOML
    case "$f" in
        json_file)
            cat > "$pkg/src/main.mkt" <<'MKT'
use std::json_file::ordered;
use std::json_file::read;
use std::bytes::equal;
fn canonical(data: &[u8], exact: bool, expected: &[u8]) -> Option<bool> uses alloc {
    let bytes = ordered(&data,exact)?;
    Some(equal(&bytes,&expected))
}
fn from_file(path: &[u8], limit: usize, exact: bool, expected: &[u8]) -> Option<bool> uses alloc,fs {
    let bytes = read(&path,limit,exact)?;
    Some(equal(&bytes,&expected))
}
fn main() uses alloc,fs {
    assert canonical(b" {\"b\":2,\"a\":1}\n",false,b"{\"a\":1,\"b\":2}") == Some(true);
    assert canonical(b" {\"b\":2,\"a\":1}\n",true,b"") == None;
    assert canonical(b"-0",true,b"-0") == Some(true);
    assert canonical(b"{\"a\":2,\"\\u0061\":3}",false,b"") == None;
    assert canonical(b"[]x",false,b"") == None;
    assert from_file(b"exact",2usize,true,b"[]") == Some(true);
    assert from_file(b"exact",1usize,false,b"") == None;
    assert from_file(b"relaxed",20usize,false,b"{\"a\":1,\"b\":2}") == Some(true);
    assert from_file(b"relaxed",20usize,true,b"") == None;
    assert from_file(b"link",2usize,true,b"") == None;
    assert from_file(b"empty",0usize,false,b"") == None;
    assert from_file(b"missing",40usize,true,b"") == None;
}
MKT
            ;;
        *) exit 2 ;;
    esac
    if [ -n "${LOCAL_STD:-}" ]; then
        cp "$LOCAL_STD/$f.mkt" "$LOCAL_STD/$f.spec.mkt" "$pkg/src/"
        printf 'mod %s;\n' "$f" > "$tmp/local"
        sed "s/^use std::${f}::/use ${f}::/" "$pkg/src/main.mkt" >> "$tmp/local"
        mv "$tmp/local" "$pkg/src/main.mkt"
    fi
    "$driver" source "$tmp/probes/$f" > "$tmp/input"
    mkdir "$tmp/files"
    printf '[]' > "$tmp/files/exact"
    printf ' {"b":2,"a":1}\n' > "$tmp/files/relaxed"
    : > "$tmp/files/empty"
    ln -s exact "$tmp/files/link"
    for tool do
        "$tool" < "$tmp/input" > "$tmp/out.c"
        build
        (cd "$tmp/files" && "$tmp/out")
    done
    if [ "${CHECK_EXAMPLES:-0}" = 1 ]; then
        printf 'std::%s passed %s examples.\n' "$f" "$count"
    else
        printf 'std::%s client passed.\n' "$f"
    fi
done

