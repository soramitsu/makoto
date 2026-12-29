#!/bin/sh
# Unmodified Kasumi client and transitive libraries, including their companions.
# Test functions run offline. No network listener or external service is used.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-kasumi-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Kasumi package failed ($1)" >&2; exit 1; }
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" "$tmp/client.c" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/program"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" "$tmp/client.c" $(pkg-config --cflags --libs openssl) -o "$tmp/program"
    fi
}
locked() {
    "$package" lock "$1" > "$tmp/lock"
    "$package" source "$1" > "$tmp/source"
    "$package" locked "$1" "$tmp/lock" > "$tmp/locked"
    cmp "$tmp/source" "$tmp/locked" || fail drift
    [ "$(grep -c '^#file ' "$tmp/locked")" -eq 43 ] || fail modules
    [ "$(grep -c '^#spec ' "$tmp/locked")" -eq 43 ] || fail specifications
    [ "$(grep -c '^#proof ' "$tmp/locked")" -eq 7 ] || fail proofs
    [ "$(grep -c '^example ' "$tmp/locked")" -eq 1031 ] || fail examples
    [ "$(grep -c '^#\[test\]' "$tmp/locked")" -eq 22 ] || fail tests
}
cat > "$tmp/expected" <<'TEXT'
truetruetruetruefalsefalsefalse
210020011220
1
2
6
3
1
6 5
2
3
3
1
5
7
0
4
1
111
10
2
10
2
TEXT
locked "$catalog/kasumi_client"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/client.c" || fail "library build"
    link -DMAKOTO_TEST
    "$tmp/program" > "$tmp/actual" || fail "library test"
    cmp "$tmp/expected" "$tmp/actual" || fail "library output"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 1031 ] || fail coverage
# Retain the nested layout package and each unmodified sibling.
for sub in h2 hex kasumi_client kasumi_client/layout/aa_kc_pad kasumi_proto prost serde_json sha2 tokio tonic url uuid; do
    mkdir -p "$tmp/$sub"
    cp -R "$catalog/$sub/Kamotsu.toml" "$catalog/$sub/src" "$tmp/$sub/"
done
mkdir -p "$tmp/point/src"
cat > "$tmp/point/Kamotsu.toml" <<'TOML'
[package]
name = "point"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
alloc = true
net = true
time = true
thread = true
rand = true

[dependencies]
kasumi_client = { path = "../kasumi_client" }
TOML
cat > "$tmp/point/src/main.mkt" <<'MKT'
fn main() uses io, alloc {
    let normal: kc_snapshot::Limits = kc_snapshot::point_limits(9000);
    let tiny: kc_snapshot::Limits = kc_snapshot::point_limits(1);
    let valid: u8 = kc_snapshot::admit(b"{}", normal);
    let invalid: u8 = kc_snapshot::admit(b"{", normal);
    let over: u8 = kc_snapshot::admit(b"{}", tiny);
    let mut out: Vec<u8> = vec_new();
    let made: u8 = kc_snapshot::point_request(b"a", b"b", normal, &mut out);
    print_uint(valid as u64);
    print_uint(invalid as u64);
    print_uint(over as u64);
    print_uint(made as u64);
    print_bytes(&out);
    let profile: Option<kc_profile::Profile> = kc_profile::load(b"[2,\"00000000000000000000000000000001\",\"team\",\"user\",[\"database\",\"00000000000000000000000000000002\"],\"https://node.test:8844\",{\"1\":[\"https://admin.test\",[\"abababababababababababababababababababababababababababababababab\"]]},\"https://node.test/mcp\",[\"/client\",\"/key\"],\"/ca\",\"cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd\",\"/token\"]");
    match profile {
        Some(p) => {
            let bound: bool = kc_profile::require_binding(&p, b"team", b"00000000000000000000000000000002", b"user", b"00000000000000000000000000000001");
            let wrong: bool = kc_profile::require_binding(&p, b"team", b"00000000000000000000000000000003", b"user", b"00000000000000000000000000000001");
            print_bool(bound);
            print_bool(wrong);
            print_bytes(&p.host);
            print_uint(p.port as u64);
            print_bytes(&p.authority);
            print_uint(p.members);
        }
        None => { print_str("rejected"); }
    }
}
MKT
locked "$tmp/point"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/client.c" || fail "client build"
    link
    out=$("$tmp/program") || fail "client run"
    [ "$out" = '0210{"documents":[{"collection":"a","id":"b"}],"queries":[],"time_bounds":null}truefalsenode.test8844node.test:88441' ] || fail "point request $out"
done
echo 'Kasumi passed 43 locked modules, 22 offline tests, 1031 checked examples and the snapshot and profile client.'
