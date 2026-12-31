# The TLS client of a native program with the server of OpenSSL 3: the
# protocol name has to be agreed, a failed handshake closes the socket, the
# client trusts no certificate that the environment names (D-211), and it
# reads no configuration file of OpenSSL (D-159). A silent peer runs into the
# deadline.
. "$here/lib.sh"
. "$here/lib-host.sh"
with_openssl
free_port
cat > client.mkt <<'END'
fn main() -> u8 uses env, fs, net {
    let host = [49u8,50u8,55u8,46u8,48u8,46u8,48u8,46u8,49u8];
    let fd = os_connect(&host, 9, PORTu16, 1000);
    if fd < 0 { return 100; }
    let mut alpn = [0u8; 1];
    let n = os_arg(1, &mut alpn);
    expect n == 1;
    if alpn[0] == 118 || alpn[0] == 100 || alpn[0] == 110 || alpn[0] == 117 {
        let protocol = b"x";
        let dns = b"localhost";
        let other = b"wrong.invalid";
        let mut rc: i64 = 0;
        if alpn[0] == 110 {
            rc = os_tls_verified(fd, &other, other.len(), &protocol, 1);
        } else if alpn[0] == 100 {
            rc = os_tls_verified(fd, &dns, dns.len(), &protocol, 1);
        } else {
            rc = os_tls_verified(fd, &host, 9, &protocol, 1);
        }
        expect rc < 0;
        return 0;
    }
    let upgrade = os_tls_connect(fd, &host, 9, &alpn, 1);
    if alpn[0] != 120 {
        expect upgrade < 0;
        let refuse = os_write(fd, &alpn, 0, 1);
        expect refuse < 0;
        return 0;
    }
    expect upgrade == 0;
    let mut der = [0u8; 2048];
    let derlen = os_tls_peer_der(fd, &mut der);
    if derlen <= 0 || derlen > 2048 { return 101; }
    let path = [100u8];
    let cert = os_open(&path, 1, 1);
    let w = os_write(cert, &der, 0, derlen as usize);
    expect w == derlen;
    let close = os_close(fd);
    expect close == 0;
    0
}
END
sed "s/PORT/$port/" client.mkt | expectations | new_host host env fs net
json --package host build
brief
client=$work/host/target/debug/host
mkdir site
cd site
configurations
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -subj /CN=test \
    -addext subjectAltName=DNS:localhost,IP:127.0.0.1 -days 1 -out crt -keyout key
openssl x509 -in crt -outform DER > want
# Eleven connections and the first tries, during which nobody listens yet.
"$ssl/bin/openssl" s_server -accept "127.0.0.1:$port" -cert crt -key key -tls1_3 -alpn x -www -naccept 11 < /dev/null > "$log/server" 2>&1 &
server=$!
trap 'kill $server 2> /dev/null || :' EXIT
tries=0
until status=0; "$client" x > "$log/client" 2>&1 || status=$?; [ "$status" != 100 ]; do
    tries=$((tries + 1))
    [ "$tries" -lt 600 ] || { echo "$0: no server on port $port" >&2; exit 1; }
    sleep 0.1
done
must test "$status" -eq 0
must cmp d want
note 'The client wrote the certificate of the server'
mode() { # WHAT COMMAND ...
    what=$1
    shift
    status=0
    "$@" > "$log/client" 2>&1 || status=$?
    must test ! -s "$log/client"
    note "$what: the client ended with $status"
}
mode 'another protocol' "$client" y
mode 'by address, with SSL_CERT_FILE' env SSL_CERT_FILE="$PWD/crt" "$client" v
mode 'by name, with SSL_CERT_FILE' env SSL_CERT_FILE="$PWD/crt" "$client" d
mode 'by a wrong name, with SSL_CERT_FILE' env SSL_CERT_FILE="$PWD/crt" "$client" n
mode 'without a file' "$client" u
for configuration in null.cnf suites.cnf; do
    for how in v x; do
        rm -f d
        mode "$how under $configuration" hostile $configuration env SSL_CERT_FILE="$PWD/crt" "$client" $how
    done
    must cmp d want
    note 'The certificate is the same'
done
hash=$(openssl x509 -in crt -noout -subject_hash)
mkdir roots
cp crt "roots/$hash.0"
mode 'by address, with SSL_CERT_DIR' env SSL_CERT_DIR="$PWD/roots" "$client" v
kill $server 2> /dev/null || :
wait $server 2> /dev/null || :
trap - EXIT
cd ..

note 'A peer that says nothing'
free_port
sed "s/PORT/$port/" <<'END' | expectations | new_host silent net time
fn main() -> u8 uses net, time {
    let host = b"127.0.0.1";
    let fd = os_connect(&host, 9, PORTu16, 200);
    expect fd > 0;
    let alpn = b"x";
    let start = os_steady_ms();
    let rc = os_tls_connect(fd, &host, 9, &alpn, 1);
    let end = os_steady_ms();
    expect rc == TIMEOUT;
    if start < 0 || start > 9000000000000000 { return 100; }
    expect end >= start + 100;
    let stale = os_net_close(fd);
    expect stale < 0;
    0
}
END
# ETIMEDOUT of this system.
case "$(uname -s)" in Darwin) timeout=-60 ;; *) timeout=-110 ;; esac
edit silent/src/main.mkt TIMEOUT "$timeout"
json --package silent build
brief
# The peer never comes to the end of its input, so it does not close.
mkfifo quiet
nc -l 127.0.0.1 "$port" < quiet > "$log/peer" &
peer=$!
exec 5> quiet
tries=0
until netstat -an | grep -Eq "[.:]$port .*LISTEN"; do
    tries=$((tries + 1))
    [ "$tries" -lt 600 ] || { kill $peer; echo "$0: no peer on port $port" >&2; exit 1; }
    sleep 0.1
done
program silent/target/debug/host
must test "$status" -eq 0
kill $peer 2> /dev/null || :
wait $peer 2> /dev/null || :
exec 5>&-
