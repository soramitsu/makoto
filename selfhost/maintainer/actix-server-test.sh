#!/bin/sh
# Compile and exercise the complete Actix server and each module that
# supplies its socket and semaphore APIs. Only local handles are used.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-actix-server.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Actix server failed ($1)" >&2; exit 1; }
mods="aw_server deadline socket tls_names wait semaphore"
{
    for m in $mods; do echo "mod $m;"; done
    cat <<'MKT'
fn main() uses io, alloc, thread, time {
    let made: Option<aw_server::Server> = aw_server::new(3);
    match made {
        Some(s) => {
            let bound: u64 = s.bound();
            print_uint(bound);
            s.note_accepted();
            s.note_accepted();
            s.note_served();
            let copy: Option<aw_server::Server> = s.clone();
            match copy {
                Some(t) => {
                    t.note_lost();
                    let obtained: Result<semaphore::Permit, u8> = t.admit(0u64);
                    match obtained {
                        Ok(p) => {
                            let in_use: u64 = s.live();
                            print_uint(in_use);
                            let units: u64 = p.release();
                            print_uint(units);
                        }
                        Err(e) => print_uint(9),
                    }
                    t.stop();
                }
                None => print_uint(9),
            }
            let active: u64 = s.live();
            let accepted: u64 = s.accepted();
            let served: u64 = s.served();
            let lost: u64 = s.lost();
            let stopped: bool = s.stopped();
            print_uint(active);
            print_uint(accepted);
            print_uint(served);
            print_uint(lost);
            print_bool(stopped);
        }
        None => print_uint(9),
    }
}
MKT
    for ext in file spec; do
        for m in $mods; do
            source="$catalog/tokio/src/$m"
            if [ "$m" = aw_server ]; then source="$catalog/actix_web/src/$m"; fi
            if [ "$ext" = spec ]; then source="$source.spec"; fi
            echo "#$ext $m"
            cat "$source.mkt"
            echo
        done
    done
} > "$tmp/client"
[ "$(grep -c '^example ' "$tmp/client")" -eq 149 ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/client")" -eq 7 ] || fail tests
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" "$tmp/server.c" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/program"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" "$tmp/server.c" $(pkg-config --cflags --libs openssl) -o "$tmp/program"
    fi
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/client" > "$tmp/server.c" || fail compile
    link
    out=$("$tmp/program") || fail client
    [ "$out" = '3110211true' ] || fail "counters $out"
    link -DMAKOTO_TEST
    out=$("$tmp/program") || fail tests
    [ "$out" = 'truetruetruetruefalsefalsefalse
210020011220
1
2
6
3
1' ] || fail "conformance $out"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/server.c")" -eq 149 ] || fail coverage
echo 'Actix server passed 6 modules, 7 tests and 149 checked examples.'

