#!/bin/sh
# Build and run the unmodified ipaddr library and its conformance
# package. The original root refers to the parent package by path "..".
set -eu
compiler=${1:?supply a bootstrap compiler}
package=${2:?supply a package driver}
checked=${3:?supply a checked compiler}
here=$(dirname "$0")
src=${IPADDR_DIR:-"$here/../libraries/ipaddr"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ipaddr.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    printf 'ipaddr check failed (%s)\n' "$1" >&2
    exit 1
}

# Length-prefixed IPv4, IPv6 and socket records. Check classification,
# canonical formatting, mapped addresses, scopes and malformed values.
{
    printf '\000'
    printf '\011127.0.0.1'
    printf '\01001.2.3.4'
    printf '\003::1'
    printf '\0071.2.3.4'
    printf '\003::F'
    printf '\020::ffff:127.0.0.1'
    printf '\002::'
    printf '\013192.168.1.1'
    printf '\007fe80::1'
    printf '\007fc00::1'
    printf '\0121.2.3.4:80'
    printf '\022[fe80::1%%12]:65535'
    printf '\012[::]:65536'
    printf '\007[::1]:0'
    printf '\047ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff'
    printf '\017255.255.255.255'
    printf '\011256.1.1.1'
    printf '\005::1::'
    printf '\0171:2:3:0:0:4:0:0'
    printf '\024[2001:db8::abcd]:443'
    printf '\022::ffff:192.0.2.128'
    printf '\011::0.0.0.1'
    printf '\013172.31.25.4'
    printf '\013169.254.0.1'
    printf '\0152001:db8::/32'
} > "$tmp/records"
cat > "$tmp/expected" <<'OUT'
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 0 0 0 0 0
P 4 0 2130706433 V4 4 V6 0 C 4 0 2130706433 F 49,50,55,46,48,46,48,46,49, L 10000 M 0 0 0 K 4 0 2130706433 S 0 0 0 0 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 0 0 0 0 0
P 6 0 1 V4 0 V6 6 C 6 0 1 F 58,58,49, L 10000 M 0 0 0 K 6 0 1 S 0 0 0 0 0
P 4 0 16909060 V4 4 V6 0 C 4 0 16909060 F 49,46,50,46,51,46,52, L 00000 M 0 0 0 K 4 0 16909060 S 0 0 0 0 0
P 6 0 15 V4 0 V6 6 C 0 0 0 F 58,58,102, L 00000 M 0 0 0 K 6 0 15 S 0 0 0 0 0
P 6 0 281472812449793 V4 0 V6 6 C 6 0 281472812449793 F 58,58,102,102,102,102,58,49,50,55,46,48,46,48,46,49, L 00000 M 4 0 2130706433 K 4 0 2130706433 S 0 0 0 0 0
P 6 0 0 V4 0 V6 6 C 6 0 0 F 58,58, L 01000 M 0 0 0 K 6 0 0 S 0 0 0 0 0
P 4 0 3232235777 V4 4 V6 0 C 4 0 3232235777 F 49,57,50,46,49,54,56,46,49,46,49, L 00100 M 0 0 0 K 4 0 3232235777 S 0 0 0 0 0
P 6 18338657682652659712 1 V4 0 V6 6 C 6 18338657682652659712 1 F 102,101,56,48,58,58,49, L 00010 M 0 0 0 K 6 18338657682652659712 1 S 0 0 0 0 0
P 6 18158513697557839872 1 V4 0 V6 6 C 6 18158513697557839872 1 F 102,99,48,48,58,58,49, L 00001 M 0 0 0 K 6 18158513697557839872 1 S 0 0 0 0 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 4 0 16909060 80 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 6 18338657682652659712 1 65535 12
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 0 0 0 0 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 6 0 1 0 0
P 6 18446744073709551615 18446744073709551615 V4 0 V6 6 C 6 18446744073709551615 18446744073709551615 F 102,102,102,102,58,102,102,102,102,58,102,102,102,102,58,102,102,102,102,58,102,102,102,102,58,102,102,102,102,58,102,102,102,102,58,102,102,102,102, L 00000 M 0 0 0 K 6 18446744073709551615 18446744073709551615 S 0 0 0 0 0
P 4 0 4294967295 V4 4 V6 0 C 4 0 4294967295 F 50,53,53,46,50,53,53,46,50,53,53,46,50,53,53, L 00000 M 0 0 0 K 4 0 4294967295 S 0 0 0 0 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 0 0 0 0 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 0 0 0 0 0
P 6 281483566841856 17179869184 V4 0 V6 6 C 0 0 0 F 49,58,50,58,51,58,58,52,58,48,58,48, L 00000 M 0 0 0 K 6 281483566841856 17179869184 S 0 0 0 0 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 6 2306139568115548160 43981 443 0
P 6 0 281473902969472 V4 0 V6 6 C 6 0 281473902969472 F 58,58,102,102,102,102,58,49,57,50,46,48,46,50,46,49,50,56, L 00000 M 4 0 3221226112 K 4 0 3221226112 S 0 0 0 0 0
P 6 0 1 V4 0 V6 6 C 0 0 0 F 58,58,49, L 10000 M 0 0 0 K 6 0 1 S 0 0 0 0 0
P 4 0 2887719172 V4 4 V6 0 C 4 0 2887719172 F 49,55,50,46,51,49,46,50,53,46,52, L 00100 M 0 0 0 K 4 0 2887719172 S 0 0 0 0 0
P 4 0 2851995649 V4 4 V6 0 C 4 0 2851995649 F 49,54,57,46,50,53,52,46,48,46,49, L 00010 M 0 0 0 K 4 0 2851995649 S 0 0 0 0 0
P 0 0 0 V4 0 V6 0 C 0 0 0 F  L 00000 M 0 0 0 K 0 0 0 S 0 0 0 0 0
OUT

host_build() {
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/program.c" -o "$tmp/program"
}

for target in library conformance; do
    dir=$src
    if [ "$target" = conformance ]; then dir=$src/conformance; fi
    "$package" lock "$dir" > "$tmp/$target.lock"
    "$package" locked "$dir" "$tmp/$target.lock" > "$tmp/input"
    "$package" source "$dir" > "$tmp/discovered"
    cmp "$tmp/input" "$tmp/discovered"
    "$package" build-locked "$dir" "$tmp/$target.lock" > "$tmp/locked.c"
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    cmp "$tmp/locked.c" "$tmp/program.c"
    for mode in ordinary checked; do
        if [ "$mode" = checked ]; then "$checked" < "$tmp/input" > "$tmp/program.c"; fi
        host_build
        "$tmp/program" < "$tmp/records" > "$tmp/out"
        if [ "$target" = conformance ]; then
            cmp "$tmp/expected" "$tmp/out"
            status=0
            printf '\005ab' | "$tmp/program" > "$tmp/out" || status=$?
            [ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] || fail "truncated $mode"
        else
            [ ! -s "$tmp/out" ] || fail "library $mode"
        fi
    done
done

# All three named proof lemmas are called on valid IPv4 spellings.
# Also exercise private biconditionals and the unchanged suffix of
# format's output buffer at loop entry, after a write and at return.
for mutation in \
    '/ensures (o0 \* 16777216/s/== o0/!= o0/' \
    's/ensures decimal_at(t, p, dec_len/ensures !decimal_at(t, p, dec_len/' \
    's/ensures v4_spelled_at(t, s as int/ensures !v4_spelled_at(t, s as int/' \
    's/ensures result <==> is_digit/ensures !result <==> is_digit/' \
    's/out\[j\] == old(out)/out[j] != old(out)/' \
    's/out\[i\] = buf\[i\];/out[i] = buf[i]; out[n] = 99;/' \
    's/out\[i\] == old(out)/out[i] != old(out)/'
do
    sed "$mutation" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/input" "$tmp/changed"; then fail "$mutation"; fi
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    host_build
    status=0
    "$tmp/program" < "$tmp/records" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 101 ] || fail "$mutation"
    grep -q 'Makoto runtime check failed' "$tmp/err" || fail "$mutation"
done

# Use a nonzero initial buffer, both initializer arms, and model
# arithmetic whose result exceeds the machine word of its argument.
"$checked" > "$tmp/program.c" <<'MKT'
mod models;
fn bump(b: &mut [u8; 2])
    ensures b[0] == old(b)[0] + 1 && b[1] == old(b)[1]
{
    b[0] = b[0] + 1;
}
fn first(b: &[u8; 2]) -> u8 { b[0] }
fn choose(x: Option<u8>) -> usize {
    let n: usize = match x {
        Some(k) => k as usize,
        None => { return 0; },
    };
    n
}
fn main() {
    let mut a: [u8; 2] = [1, 2];
    bump(&mut a);
    assert first(&a) == 2;
    assert choose(Some(5u8)) == 5 && choose(None) == 0;
    assert models::ok(255);
}
#file models
pub fn ok(x: u8) -> bool { true }
#spec models
spec fn wider(x: u8) -> int {
    let q = x + 1;
    q
}
pub fn ok(x: u8) -> bool
    ensures result <==> wider(x) == 256;
MKT
host_build
"$tmp/program"

reject() {
    status=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || status=$?
    [ "$status" -eq 1 ] || fail "$1"
}
reject width 'fn f(a: &[u8; 2]) {} fn main() { let b: [u8; 1] = [1]; f(&b); }'
reject inferred-width 'fn f(a: &mut [u8; 3]) {} fn make() -> [u8; 2] { [1,2] } fn main() { let mut b = make(); f(&mut b); }'
reject dynamic 'fn f(a: &mut [u8; 2]) {} fn g(b: &mut [u8]) { f(&mut b); } fn main() {}'
reject readonly 'fn f(a: &[u8; 2]) { a[0] = 7; } fn main() {}'
reject alias 'fn f(a: &mut [u8; 2], b: &[u8; 2]) {} fn main() { let mut x: [u8; 2] = [1, 2]; f(&mut x, &x); }'
reject bad-arm 'fn f(x: Option<u8>) { let b: u8 = match x { Some(k) => k, None => false, }; } fn main() {}'
reject shadow 'fn f(x: Option<u8>) { let b: u8 = match x { Some(x) => x, None => 0, }; } fn main() {}'
reject escape 'fn f(x: Option<u8>) { let b: u8 = match x { Some(k) => k, None => k, }; } fn main() {}'
reject nonexhaustive 'fn f(x: Option<u8>) { let b: u8 = match x { Some(k) => k, }; } fn main() {}'
reject duplicate 'fn f(x: Option<u8>) { let b: u8 = match x { Some(k) => k, Some(t) => t, }; } fn main() {}'
reject executable-iff 'fn main() { assert true <==> false; }'
reject nonboolean-iff 'fn f(x: u8) ensures x <==> true {} fn main() {}'
reject invalid-model 'mod m; fn main() {} #file m pub fn check() {} #spec m spec fn broken(x: int) -> bool { let a = x; unknown }'

# Lock checks use an isolated copy of the original relative layout.
lib=$tmp/parent
app=$lib/conformance
mkdir -p "$lib/src" "$app/src"
cp "$src/Kamotsu.toml" "$lib/"
cp "$src"/src/ipaddr*.mkt "$lib/src/"
cp "$src/conformance/Kamotsu.toml" "$app/"
cp "$src/conformance/src/main.mkt" "$app/src/"
"$package" locked "$app" "$tmp/conformance.lock" > "$tmp/copy"
cmp "$tmp/input" "$tmp/copy"
refuse() {
    code=0
    "$package" "$@" > "$tmp/refused" 2> "$tmp/err" || code=$?
    [ "$code" -eq 1 ] && [ ! -s "$tmp/refused" ] || fail "package $1"
}
for file in "$lib"/src/*.mkt "$lib/Kamotsu.toml" "$app/src/main.mkt" "$app/Kamotsu.toml"; do
    cp "$file" "$tmp/before"
    printf '\n' >> "$file"
    refuse locked "$app" "$tmp/conformance.lock"
    refuse build-locked "$app" "$tmp/conformance.lock"
    cp "$tmp/before" "$file"
done

"$package" locked "$app" "$tmp/conformance.lock" > "$tmp/copy"
cmp "$tmp/input" "$tmp/copy"
printf 'Makoto ipaddr, conformance vectors and contract tests passed\n'
