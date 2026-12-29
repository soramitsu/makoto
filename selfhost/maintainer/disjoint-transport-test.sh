#!/bin/sh
# Use the server and both linear socket types from the pinned modules.
# The channel is empty. No socket is created and no traffic occurs.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-actix-transport.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Actix transport failed ($1)" >&2; exit 1; }
mods="aw_server deadline socket tls_names wait semaphore"
{
    for m in $mods; do echo "mod $m;"; done
    cat <<'MKT'
fn server_checks() uses io, alloc, thread, time {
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
struct Session { buffer: Vec<u8>, listener: Option<aw_server::Server> }
fn attach(listener: &aw_server::Server) -> Session uses alloc {
    Session { buffer: vec_new(), listener: listener.clone() }
}
fn finish_one(st: &Session) uses thread {
    match st.listener {
        Some(h) => h.note_served(),
        None => {}
    }
}
fn stopped(st: &Session) -> bool uses thread {
    match st.listener {
        Some(h) => h.stopped(),
        None => false,
    }
}
#[linear]
struct Channel {
    stream: Option<Result<socket::TcpStream, socket::TlsStream>>,
}
fn unopened() -> Result<Channel, i64> {
    Ok(Channel { stream: None })
}
fn category(c: &Channel) -> u64 {
    match c.stream {
        Some(Ok(_)) => 1,
        Some(Err(_)) => 2,
        None => 0,
    }
}
fn finish_io(io: Option<Result<socket::TcpStream, socket::TlsStream>>) -> i64 uses net
    ensures match io { None => result == -9, Some(_) => true }
{
    match io {
        Some(r) => match r {
            Ok(plain) => plain.close(),
            Err(secure) => secure.close(),
        },
        None => -9,
    }
}
fn release(c: Channel) -> i64 uses net {
    let Channel { stream } = c;
    finish_io(stream)
}
fn unwrap_channel(c: Channel) -> Result<Result<socket::TcpStream, socket::TlsStream>, i64>
    ensures match c.stream {
        None => match result { Ok(_) => false, Err(e) => e == -9 },
        Some(_) => match result { Ok(_) => true, Err(_) => false },
    }
{
    let Channel { stream } = c;
    match stream {
        Some(r) => Ok(r),
        None => Err(-9),
    }
}
fn transfer() -> i64 uses net {
    let device: Channel = match unopened() {
        Ok(c) => c,
        Err(_) => { return -1; }
    };
    let held: Result<Result<socket::TcpStream, socket::TlsStream>, i64> = unwrap_channel(device);
    match held {
        Ok(raw) => match raw {
            Ok(plain) => plain.close(),
            Err(secure) => secure.close(),
        },
        Err(code) => code,
    }
}
fn exercise() -> i64 uses io, net {
    let device: Channel = match unopened() {
        Ok(c) => c,
        Err(_) => { return -1; }
    };
    let k: u64 = category(&device);
    let code: i64 = release(device);
    print_uint(k);
    code
}
fn main() uses io, alloc, thread, net, time {
    server_checks();
    let made: Option<aw_server::Server> = aw_server::new(1);
    match made {
        Some(handle) => {
            let session: Session = attach(&handle);
            finish_one(&session);
            let n: u64 = handle.served();
            print_uint(n);
            let active: bool = stopped(&session);
            print_bool(active);
            handle.stop();
            let done: bool = stopped(&session);
            print_bool(done);
        }
        None => print_uint(9),
    }
    let status: i64 = exercise();
    print_int(status);
    let moved: i64 = transfer();
    print_int(moved);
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
    [ "$out" = '3110211true1falsetrue0-9-9' ] || fail "counters $out"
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
echo 'Actix transport handovers and retained server state passed 6 modules, 7 tests and 149 checked examples.'


