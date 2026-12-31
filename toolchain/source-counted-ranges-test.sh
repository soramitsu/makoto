#!/bin/sh
# Compare the real std::crc64_xz import and changed counted ranges with
# source inventories independently observed on the bootstrap compiler.
set -eu
export LC_ALL=C
derive=$1
driver=$2
test "$#" = 2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ranges.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/diagnostic" || rc=$?
    if test "$rc" != 1 || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/diagnostic" >&2
        exit 1
    fi
}
pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
printf '%s\n' 'use std::crc64_xz::extend;' 'fn main() {}' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
seed=762455379f9f06a3dcb60019df78895565d2ae7a78dd333175a62dc8d1c860cc
source=57f0dc337bce85f59ad4dc414fb3a9a89f46471dc92d69cd2815f046ba5b9b44
archive=de17c5afb4a7cf07aa3fb19fd0d7821c88abac0a5e9dabdeeafe93b9afa90483
printf 'makoto-seed/1 sha256:%s\n' "$seed" > "$work/expected"
cmp "$work/lock" "$work/expected"
test "$(digest < "$work/input")" = "$source"
"$derive" inventory-full "$work/input" > "$work/output"
test "$(digest < "$work/output")" = "$archive"
printf 'makoto-source-payload/1 sha256:%s sha256:%s sha256:%s 36\n' "$seed" "$source" "$archive" > "$work/expected"
"$derive" source-payload-candidate-v1 "$pkg" > "$work/pin"
cmp "$work/pin" "$work/expected"
"$derive" issue-payload-v1 "$pkg" "$work/pin" > "$work/wire"
"$derive" source-payload-v1 "$pkg" "$work/pin" "$work/wire" > "$work/verified"
grep -Fx '36 declared source payload proofs independently replayed.' "$work/verified" > /dev/null
sed '$d' "$work/wire" > "$work/short"
reject source-payload-v1 "$pkg" "$work/pin" "$work/short"
sed 's/ 36$/ 35/' "$work/pin" > "$work/wrong"
reject issue-payload-v1 "$pkg" "$work/wrong"
reject source-payload-v1 "$pkg" "$work/wrong" "$work/wire"

mutate() {
    sed "$1" "$work/input" > "$work/changed"
    if cmp -s "$work/input" "$work/changed"; then
        echo "Mutation had no effect ($1)" >&2
        exit 1
    fi
}
match() {
    mutate "$1"
    "$derive" inventory-full "$work/changed" > "$work/output"
    test "$(digest < "$work/output")" = "$2"
}
refuse() {
    mutate "$1"
    reject inventory-full "$work/changed"
    if test "$#" = 2; then
        grep -Fx "Cannot establish __std_crc64_xz::$2" "$work/diagnostic" > /dev/null
    fi
}
match 's/0u32\.\.8u32/0usize..8usize/' acb2481ee0dddb0a5fcc7b55518e8fa8f05bbe7cf5fa17f61d5688d128563a19
match 's/8u32/7u32/' 61a120471eef30a1433d22601f66bbbefa0c300d6d2aa7eaa9eb4c94da3b2057
match 's/0u32/1u32/' 2a477fd4c04446b558bbca9b61209afffdf4b155b15e986674dc25521c2d8e3b
match 's/0xc96c5795d7870f42/0xc96c5795d7870f43/' 414c916d07b53799fd43dc0c82878fdace2880ce5af87f8cd07a84138486aecd
match 's/bit in/lane in/' ddbd98b10a890b852758d6f18bfaf9ac149064eb26ef8ae95c9ffeba3f7155c4
match 's/u64::MAX/18446744073709551615/g' "$archive"
match 's/0xce4e879366b8c328/0xce4e879366b8c328u64/g' "$archive"
refuse 's/extend(0,\[\]) == 0/extend(0,[]) == 1/' '@example1#d.example.2'
refuse 's/extend(1,\[\]) != 0/extend(1,[]) == 0/' '@example4#d.example.2'
refuse 's/== u64::MAX/== 1/' '@example2#d.example.2'
refuse 's/state >> 1/state >> 64/' 'extend#s28.shift.1'
refuse 's/8u32/8u64/'
refuse 's/0u32/0u64/'
refuse 's/8u32/8/'
refuse 's/8u32/4294967296u32/'
refuse 's/8u32/8usize/'
refuse 's/8u32/8i32/'
refuse 's/8u32/8u32 + bit/'
refuse 's/bit in/i in/'
refuse 's/8u32 {/8u32 invariant bit <= 8 {/'
refuse 's/== u64::MAX/== u32::MAX/'
refuse 's/== u64::MAX/== usize::MAX/'
refuse 's/(u64::MAX,/(u32::MAX,/'
refuse 's/== u64::MAX/== u64::BAD/'
refuse 's/== u64::MAX/== 18446744073709551616/'
refuse 's/== u64::MAX/== -1/'
refuse 's/== u64::MAX/>= u64::MAX/'
echo 'std::crc64_xz passed 36 replay checks, 8 exact inventories and 23 refusals.'
