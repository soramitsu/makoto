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
for f in ${CLIENTS:-bit_fields};do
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
TOML
    case "$f" in
        bit_fields)
            cat > "$pkg/src/main.mkt" <<'MKT'
use std::bit_fields::gather128;
use std::bit_fields::scatter128;
fn main() {
    let word = 0x80000000000000010000000000000000u128;
    let positions = b"\x00\x40\x7f";
    assert gather128(word, &positions) == Some(6u64);
    assert scatter128(1u128, &positions, 6u64) == Some(word);
    assert scatter128(word, &positions, 1u64) == Some(1u128);
    assert gather128(18u128, b"\x04\x03\x01") == Some(5u64);
    assert scatter128(5u128, b"\x04\x03\x01", 13u64) == Some(23u128);
    assert gather128(0u128, b"\x7f\x7f") == None;
    assert scatter128(0u128, b"\x80", 1u64) == None;
    assert scatter128(0u128, b"", 0u64) == None;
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
    for tool do
        "$tool" < "$tmp/input" > "$tmp/out.c"
        build
        "$tmp/out"
        if [ "${REFUTE_EXAMPLES:-0}" = 1 ]; then
            [ "${CHECK_EXAMPLES:-0}" = 1 ] || exit 2
            for example in gather128 scatter128; do
                test "$(grep -c "^example $example(.*) != " "$tmp/input")" = 1
                sed "/^example $example(.*) != /s/ != / == /" "$tmp/input" > "$tmp/bad"
                if cmp -s "$tmp/input" "$tmp/bad"; then exit 1; fi
                "$tool" < "$tmp/bad" > "$tmp/out.c"
                build
                result=0
                "$tmp/out" > "$tmp/log" 2>&1 || result=$?
                test "$result" = 101
                grep -q 'Makoto runtime check failed' "$tmp/log"
                printf 'std::%s rejected the inverted %s example.\n' "$f" "$example"
            done
        fi
    done
    if [ "${CHECK_EXAMPLES:-0}" = 1 ]; then
        printf 'std::%s passed %s examples.\n' "$f" "$count"
    else
        printf 'std::%s client passed.\n' "$f"
    fi
done

