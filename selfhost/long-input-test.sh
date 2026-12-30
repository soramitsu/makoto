#!/bin/sh
# Give the protocol libraries inputs far longer than the 1,024 steps a
# recursive model may take. Regular builds evaluate loop invariants, so
# a model that recurses once a byte ends the process and a quantified
# invariant costs the square of the length. The processor time limit
# makes the second kind fail too.
set -eu
seed=${1:?path to makoto-seed}
package=${2:?path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
libraries=${3:-"$here/../libraries"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-long-input.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# check NAME LIBRARY/MODULE...: link the named modules with
# long-input/NAME.mkt and compare the output with standard input.
flags=
accept=
capabilities='[capabilities]
io = true
alloc = true
net = true
time = true
thread = true'
check() {
    name=$1
    dir="$tmp/$name"
    shift
    mkdir -p "$dir/src" "$dir/library/src"
    modules=
    for module; do
        cp "$libraries/${module%/*}/src/${module#*/}".*mkt "$dir/library/src/"
        modules="$modules${modules:+, }\"${module#*/}\""
    done
    if [ -n "$accept" ]; then
        cat "$here/long-input/accept.mkt" >> "$dir/library/src/aw_conn.mkt"
        printf '%s\n' 'pub fn test_accept(lis: &socket::TcpListener) -> Option<Conn> uses net, time;' \
            >> "$dir/library/src/aw_conn.spec.mkt"
    fi
    printf '%s\n' '[package]' 'name = "library"' 'version = "0.1.0"' 'edition = "2027"' \
        '[toolchain]' 'makoto = "0.2.0"' '[library]' "modules = [$modules]" \
        "$capabilities" > "$dir/library/Kamotsu.toml"
    cp "$here/long-input/$name.mkt" "$dir/src/main.mkt"
    printf '%s\n' '[package]' "name = \"long_$name\"" 'version = "0.1.0"' 'edition = "2027"' \
        '[toolchain]' 'makoto = "0.2.0"' "$capabilities" '[dependencies]' 'library = { path = "library" }' > "$dir/Kamotsu.toml"
    "$package" source "$dir" > "$dir/input"
    "$seed" < "$dir/input" > "$dir/program.c"
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$dir/program.c" $flags -o "$dir/program"
    cat > "$dir/expected"
    code=0
    ( ulimit -t 10; "$dir/program" < /dev/null > "$dir/actual" 2> "$dir/log" ) || code=$?
    if [ "$code" != 0 ] || ! cmp -s "$dir/expected" "$dir/actual"; then
        echo "Long $name input failed with status $code" >&2
        cat "$dir/actual" "$dir/log" >&2
        exit 1
    fi
    echo "Long $name input passed."
}

check websocket websocket/ws_utf8 websocket/ws_proto websocket/ws_frame websocket/ws_conn <<'OUT'
0
86 74 110
true
0 200003 74
8
OUT

check http1 http1/h1_bytes http1/h1_head http1/h1_fields http1/h1_framing http1/h1_writer http1/h1_cors <<'OUT'
0
-2
130998
-2
-100
-100
-5
-4
-6
-2
0
7
-20
-20
7
-1
0
95
-1
truefalse 0
1
1
falsefalse -1
-61
-63
OUT

check protobuf prost/prost prost/prost_utf8 prost/prost_encode tonic/tn_status <<'OUT'
truetruefalsefalsefalse
46
66668 75 75 37 52 46
true133491 133495 0 127 208 134 3
OUT

# The server links OpenSSL. Its test uses one loopback connection.
accept=1
flags="-pthread $(pkg-config --cflags --libs openssl)"
check actix_web tokio/deadline tokio/socket tokio/tls_names tokio/wait tokio/semaphore \
    http1/h1_bytes http1/h1_head http1/h1_request http1/h1_fields http1/h1_framing \
    http1/h1_chunked http1/h1_response http1/h1_target http1/h1_writer http1/h1_cors \
    actix_web/aw_date actix_web/aw_route actix_web/aw_response actix_web/aw_config \
    actix_web/aw_request actix_web/aw_server actix_web/aw_conn <<'OUT'
0 -1 -2 -3 0 
HTTP/1.1 204 No Content|||HTTP/1.1 200 OK||content-length: 2||ok
HTTP/1.1 304 Not Modified|||HTTP/1.1 200 OK||content-length: 2||ok
HTTP/1.1 200 OK||transfer-encoding: chunked||0||HTTP/1.1 200 OK||content-length: 2||ok
100 200
falseHTTP/1.1 400 Bad Request
OUT
