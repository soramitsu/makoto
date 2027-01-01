#!/bin/sh
# Execute the complete locked Tonic source closure. The original
# tests use local handles and malformed arguments without networking.
set -eu
regular=$1
checked=$2
package=$3
root=$4/tonic
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tonic.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Tonic package failed ($1)" >&2; exit 1; }
"$package" freeze "$root" "$tmp/pin"
"$package" locked "$root" "$tmp/pin" > "$tmp/source"
[ "$(grep -c '^#file ' "$tmp/source")" -eq 21 ] || fail sources
[ "$(grep -c '^#spec ' "$tmp/source")" -eq 21 ] || fail companions
[ "$(grep -c '^#proof ' "$tmp/source")" -eq 1 ] || fail proofs
[ "$(grep -c '^example ' "$tmp/source")" -eq 364 ] || fail proposals
[ "$(grep -c '^#\[test\]' "$tmp/source")" -eq 17 ] || fail tests
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/program"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" $(pkg-config --cflags --libs openssl) -o "$tmp/program"
    fi
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/source" > "$tmp/package.c" || fail compile
    awk '/^#\[test\]/{ getline; sub(/\(.*/,"",$2);print $2 }' "$tmp/source" > "$tmp/names"
    while read -r name; do
        grep -Eq "^f_[0-9]+_$name\\(\\);" "$tmp/package.c" || fail "$name"
    done < "$tmp/names"
    link -DMAKOTO_TEST "$tmp/package.c"
    out=$("$tmp/program") || fail execution
    [ "$out" = 'truetruetruetruefalsefalsefalse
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
2' ] || fail "output $out"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/package.c")" -eq 364 ] || fail coverage
# Use a fresh entry point against the same locked modules. Closing
# a shared handle wakes the worker without opening a network connection.
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
sh "$here/detached-monitor.sh" > "$tmp/monitor.c"
cat > "$tmp/client" <<'MKT'
use tn_call::Target;
use tn_pool::Pool;
fn octet(n: u8) -> Vec<u8> uses alloc {
    let mut bytes: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut bytes, 1);
    assert ok;
    vec_push(&mut bytes, n);
    bytes
}
fn main() uses alloc, io, net, thread, time {
    let host: Vec<u8> = octet(104);
    let name: Vec<u8> = octet(104);
    let authority: Vec<u8> = octet(104);
    let roots: Vec<u8> = octet(1);
    let t: Target = Target { host: host, port: 1, server_name: name, authority: authority,
        roots: roots, cert_chain: vec_new(), key: vec_new(), pins: vec_new(), connect_ms: 1, max_send: 1 };
    let pool: Option<Pool> = tn_pool::start(&t, 1, 2);
    match pool {
        None => print_uint(0),
        Some(p) => {
            let other: Option<Pool> = tn_pool::share(&p);
            match other {
                None => print_uint(1),
                Some(q) => {
                    let closed: bool = tn_pool::close(&q);
                    assert closed;
                    print_uint(2);
                }
            }
        }
    }
    assert t.host[0] == 104 && t.roots[0] == 1;
}
MKT
[ "$(grep -c '^fn main() {}$' "$tmp/source")" -eq 1 ] || fail entry
sed -e "/^fn main() {}\$/r $tmp/client" -e '/^fn main() {}$/d' "$tmp/source" > "$tmp/input"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/input" > "$tmp/generated.c" || fail pool
    link -DFAIL_AT=0 -DFAST=0 "$tmp/monitor.c"
    for run in 1 2 3 4 5; do
        out=$("$tmp/program") || fail "worker cleanup $run"
        [ "$out" = 2 ] || fail "pool $run"
    done
done
echo 'Locked Tonic passed 21 modules, 17 tests, 364 checked examples and five pool lifetimes per build.'
