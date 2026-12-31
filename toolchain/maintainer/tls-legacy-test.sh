#!/bin/sh
# Only the legacy mode groups verified client upgrades under io.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-legacy-tls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/calls" <<'MKT'
fn main() uses io {
    let h = os_tls_verified(-1,b"localhost",9,b"h2",2);
    assert h < 0;
    let mut out = [0u8;32];
    let size = os_tls_peer_der(-1,&mut out);
    assert size < 0;
}
MKT
for tool in "$1" "$2"; do
    { printf '#io01\n'; cat "$tmp/calls"; } | "$tool" > "$tmp/legacy.c"
    grep -q 'f_os_tls_verified' "$tmp/legacy.c"
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" -std=c11 -pthread -Werror=return-type -I"$OPENSSL_PREFIX/include" "$tmp/legacy.c" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/check"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$tmp/legacy.c" $(pkg-config --cflags --libs openssl) -o "$tmp/check"
    fi
    "$tmp/check"
    rc=0
    "$tool" < "$tmp/calls" > "$tmp/none" 2> "$tmp/err" || rc=$?
    [ "$rc" -eq 1 ] || exit 1
    while read -r src; do
        rc=0
        printf '#io01\n%s\n' "$src" | "$tool" > "$tmp/none" 2> "$tmp/err" || rc=$?
        [ "$rc" -eq 1 ] || exit 1
    done <<'BAD'
fn main() uses io {let h = os_tls_connect(-1,b"localhost",9,b"h2",2);}
fn main() uses io {let h = os_tls_client(-1,b"localhost",9,b"",b"",b"",b"",0);}
fn main() uses io {let h = os_tls_server(-1,b"",b"",b"",b"",0);}
fn main() uses io {let h = os_tls_server_no_client_auth(-1,b"",b"",b"",0);}
fn main() uses io {let mut b = [0u8;8]; let h = os_tls_alpn(-1,&mut b);}
fn main() uses io {let h = os_listen(b"127.0.0.1",9,0,1);}
fn main() {let h = os_tls_verified(-1,b"localhost",9,b"h2",2);}
BAD
done
echo 'Legacy io accepted verified upgrades and peer DER, with 8 refusal controls.'
