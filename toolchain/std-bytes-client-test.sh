#!/bin/sh
# Compare and search byte slices at the boundaries where std::bytes splits its
# work. These are values of one run, so a client checks them and not a proof.
# Arguments are the package source driver and one or more compiler seeds.
set -eu
[ "$#" -ge 2 ] || exit 2
driver=$1
shift
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bytes-client.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir -p "$tmp/pkg/src"
cat > "$tmp/pkg/Kamotsu.toml" <<'TOML'
[package]
name = "bytes_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
TOML
cat > "$tmp/pkg/src/main.mkt" <<'MKT'
use std::bytes::equal;
use std::bytes::find;
use std::bytes::starts_with;
use std::bytes::ends_with;

fn compare_across_splits() {
    let mut data = [0u8; 76];
    let mut part = [0u8; 71];
    data[0] = 255;
    data[75] = 128;
    let held11 = equal(b"", b"");
    assert held11;
    let held1 = starts_with(&data, b"");
    assert held1;
    let held2 = ends_with(&data, b"");
    assert held2;
    let held3 = !starts_with(&data, &part);
    assert held3;
    let held4 = !ends_with(&data, &part);
    assert held4;
    let held5 = equal(&data[3..74], &part);
    assert held5;
    let held6 = starts_with(&data[1..76], &part);
    assert held6;
    let held7 = ends_with(&data[0..75], &part);
    assert held7;
    for i in 0usize..part.len() {
        part[i] = 1;
        let held8 = !equal(&data[3..74], &part);
        assert held8;
        let held9 = !starts_with(&data[1..76], &part);
        assert held9;
        let held10 = !ends_with(&data[0..75], &part);
        assert held10;
        part[i] = 0;
    }
}

fn find_in_zero_padding() {
    let mut data = [0u8; 24];
    let mut needle = [0u8; 16];
    needle[15] = 255;
    let absent = find(&data, &needle, 0);
    data[23] = 255;
    let last = find(&data, &needle, 1);
    let past = find(&data, &needle, 9);
    data[12] = 1;
    let broken = find(&data, &needle, 1);
    assert absent == 24;
    assert last == 8;
    assert past == 24;
    assert broken == 24;
}

fn find_across_ranges() {
    let mut data = [0u8; 47];
    let mut needle = [0u8; 8];
    needle[7] = 255;
    // Starts 8..40 split at 24. The first match crosses that boundary.
    data[30] = 255;
    data[46] = 255;
    let first = find(&data, &needle, 0);
    assert first == 23;
    let second = find(&data, &needle, 24);
    assert second == 39;
    data[30] = 0;
    let last = find(&data, &needle, 0);
    assert last == 39;
    data[46] = 0;
    let missing = find(&data, &needle, 0);
    assert missing == data.len();
}

fn main() uses alloc {
    compare_across_splits();
    find_in_zero_padding();
    find_across_ranges();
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
printf 'std::bytes client passed.\n'

