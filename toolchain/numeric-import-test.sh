#!/bin/sh
# Resolve only the requested modules. The table includes transitive
# imports and proof files alongside each implementation.
set -eu
driver=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-numeric.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "numeric_import"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
EOF
run() {
    "$driver" lock "$tmp" > "$tmp/pin"
    "$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
    [ "$(grep -c '^#file ' "$tmp/input")" -eq "$1" ]
    "$driver" build-locked "$tmp" "$tmp/pin" > "$tmp/normal.c"
    "$checked" < "$tmp/input" > "$tmp/checked.c"
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" -eq "$2" ]
    for mode in normal checked; do
        "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/$mode.c" -o "$tmp/program"
        "$tmp/program"
    done
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/checked.c" -o "$tmp/test"
    "$tmp/test"
}
cat > "$tmp/src/main.mkt" <<'EOF'
use std::statistics::median_rank95;
use std::statistics::median_bits;
fn main() {
    let mut values: [u64; 3] = [0x4000000000000000u64, 0, 0x3ff0000000000000u64];
    let median = median_bits(&mut values);
    match median { Some(x) => { assert x == 0x3ff0000000000000u64; }, None => { assert false; } }
    assert values[0] == 0 && values[2] == 0x4000000000000000u64;
    assert median_rank95(100) == 40;
}
EOF
run 2 29
grep -q '^#file __std_binary64$' "$tmp/input"
cat > "$tmp/src/main.mkt" <<'EOF'
use std::bigint::pow;
fn main() {
    let n: BigInt = pow(-2, 200);
    assert n == 1606938044258990275541962092341162602522202993782792835301376;
}
EOF
run 1 15
cat > "$tmp/src/main.mkt" <<'EOF'
use std::uint::U256;
use std::uint::from_u128;
use std::uint::wrapping_add;
fn main() {
    let large: U256 = from_u128(u128::MAX);
    let one: U256 = from_u128(1);
    let sum: U256 = wrapping_add(large, one);
    assert sum.hi == 1 && sum.lo == 0;
}
EOF
run 1 73
grep -q '^#proof __std_uint$' "$tmp/input"
echo 'Statistics, big integer, U256 imports and 117 checked examples passed.'
