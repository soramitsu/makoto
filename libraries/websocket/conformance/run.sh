#!/bin/sh
# Conformance of the WebSocket library over loopback connections.
#
# usage: run.sh
#
# A peer written in Makoto (peer/) and Node's built-in WebSocket client play
# complete and broken exchanges with the two programs in server/ and client/.
# Each program is built twice:
#
# - as a plain build, for all cases;
# - with every contract checked, for the cases whose messages have at most 4,096
#   bytes (NOTES.md has the reason).
#
# The output says which cases ran in which build. The pinned libraries must be
# checked out beside this one. BIN names the directory of the Makoto tools and
# NODE the Node program. PROGRAMS can name a directory with earlier builds of
# peer, server, client, server-contracts and client-contracts. SANITIZE=1 adds
# the address and undefined behavior sanitizers to the plain builds and leaves
# loop invariants and proof blocks out of them. ACTIX names a native build of
# server/actix.mkt and adds its runs.
#
# On the current sources of tokio the runs over TLS fail, because
# `tls_server_no_client_auth` always returns -EINVAL. The script names these runs
# KNOWN and exits 1. See "Known failures" in NOTES.md.
set -eu
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
node=${NODE:-node}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-websocket.XXXXXXXX")
pid=
trap '[ -z "$pid" ] || kill "$pid" 2>/dev/null || :; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
failed=0
known=0

build=$here/../../tokio/conformance/build.sh
if [ -n "${PROGRAMS-}" ]; then
    for name in peer server client server-contracts client-contracts; do
        if [ ! -x "$PROGRAMS/$name" ]; then
            echo "$0: $PROGRAMS has no program $name" >&2
            exit 1
        fi
        cp "$PROGRAMS/$name" "$work/$name"
    done
fi
if ! command -v "$node" > /dev/null; then
    echo "$0: NODE=$node is not a program" >&2
    exit 1
fi
if [ -n "${ACTIX-}" ] && [ ! -x "$ACTIX" ]; then
    echo "$0: ACTIX=$ACTIX is not a program" >&2
    exit 1
fi

# Each line of outcomes holds a case, the checks that failed in the peer, and
# the start of the line that the program owes for that connection. An error
# line must report the length zero.
judge() { # LABEL CASES STATUS
    awk -F '\t' -v label="$1" -v cases="$2" -v status="$3" '
        NR == FNR { name[NR] = $1; want[NR] = $NF; if (NF != 2) wrong[NR] = $0; n = NR; next }
        { line[FNR] = $0; lines = FNR }
        END {
            for (i = 1; i <= n; i++) {
                why = wrong[i]
                if (why == "" && index(line[i], "conn " (i - 1) " " want[i]) != 1)
                    why = "got \"" line[i] "\", expected \"" want[i] "\""
                if (why == "" && line[i] ~ / (error|io) / && line[i] !~ / len 0$/)
                    why = "a length in \"" line[i] "\""
                if (why != "" && ++bad <= 10) print "FAIL " name[i] ": " why
            }
            if (bad > 10) printf "FAIL %d more cases\n", bad - 10
            printf "%s: %d cases, %d failures\n", label, n, bad
            if (n != cases || lines != n + 1 || line[lines] != "done " n || status != 0) {
                printf "FAIL %s: expected %d cases, exit status %d\n", label, cases, status
                bad++
            }
            exit bad > 0
        }' "$work/outcomes" "$work/lines" || failed=$((failed + 1))
}

# macOS can leave the TCP sockets out of netstat's list, depending on the program
# that started this script. lsof finds them then.
listens() {
    netstat -an | grep -Eq "127\.0\.0\.1[.:]$port .*LISTEN" ||
        lsof -nP -iTCP:"$port" -sTCP:LISTEN > /dev/null 2>&1
}

serve() { # PROGRAM CONNECTIONS MODE [CERTIFICATE KEY]
    port=$("$work/peer" port)
    "$1" "$2" "$port" "$3" "${4-}" "${5-}" > "$work/output" &
    pid=$!
    until listens; do
        kill -0 "$pid"
        sleep 0.1
    done
}

# Wait for the program in the background and leave its result in status.
collect() {
    status=0
    wait "$pid" || status=$?
    pid=
}

# Set `cases` for the build under test. All cases of the run, with those left
# out, must be TOTAL.
number() { # TOTAL server|client SEED RANDOM [MODE]
    total=$1
    shift
    "$work/peer" count "$1" "$2" "$3" "$limit" ${4+"$4"} > "$work/number"
    read -r cases over < "$work/number"
    if [ "$((cases + over))" -ne "$total" ]; then
        echo "FAIL $label: $cases cases and $over left out, expected $total"
        failed=$((failed + 1))
    fi
    [ "$over" -eq 0 ] || echo "$label: $over cases left out, a message has more than $limit bytes"
}

# Whether the server refused every connection with the status of the known
# failure and did nothing else. actix_web does not pass the status on.
refused() { # MODE
    refusal=-22
    [ "$1" != 4 ] || refusal=-70
    awk -v cases="$cases" -v refusal="$refusal" '
        NR <= cases && $0 != "conn " (NR - 1) " handshake " refusal " tls" { odd = 1 }
        END { exit odd || NR != cases + 1 || $0 != "done " cases }' "$work/lines"
}

server_run() { # TOTAL SEED RANDOM MODE [tls]
    label="server mode $4 seed $2${5:+ over TLS}, $kind"
    number "$1" server "$2" "$3" "$4"
    if [ -n "${5-}" ]; then
        serve "$server" "$cases" "$4" "$work/tls/server.pem" "$work/tls/server.key"
        set -- "$port" "$2" "$3" "$limit" "$4" "$work/tls/ca.pem"
    else
        serve "$server" "$cases" "$4"
        set -- "$port" "$2" "$3" "$limit" "$4"
    fi
    peer=0
    "$work/peer" server "$@" > "$work/outcomes" || peer=$?
    collect
    # The first line names the port.
    sed 1d "$work/output" > "$work/lines"
    if [ -n "${6-}" ] && refused "$5"; then
        echo "KNOWN $label: 0 of $cases cases pass, tokio refuses every TLS connection"
        known=$((known + 1))
        return
    fi
    judge "$label" "$cases" "$((status + peer))"
}

client_run() { # TOTAL SEED RANDOM
    label="client seed $2, $kind"
    number "$1" client "$2" "$3"
    rm -f "$work/ready"
    "$work/peer" client "$work/ready" "$2" "$3" "$limit" > "$work/outcomes" &
    pid=$!
    until [ -s "$work/ready" ]; do
        kill -0 "$pid"
        sleep 1
    done
    result=0
    "$client" "$(cat "$work/ready")" "$cases" > "$work/lines" || result=$?
    collect
    judge "$label" "$cases" "$((status + result))"
}

node_run() { # MODE
    label="Node, server mode $1, $kind"
    serve "$server" 5 "$1"
    result=0
    "$node" "$here/node_client.mjs" "$port" > "$work/node" || result=$?
    collect
    sed 1d "$work/output" > "$work/lines"
    cat > "$work/expected" <<'EXPECTED'
conn 0 close 1000 6 msgs 26
conn 1 close 4001 9 msgs 7
conn 2 close 1000 2 msgs 300
conn 3 close 0 0 msgs 1
conn 4 error -9 sent 1009 msgs 0 len 0
done 5
EXPECTED
    passed=$(sed -n 's/^{"name":"\([a-z-]*\)","ok":true,.*/\1/p' "$work/node" | tr '\n' ' ')
    if [ "$passed" = 'text-echo binary-echo many-messages close-without-status frame-over-limit ' ] &&
        [ "$((status + result))" -eq 0 ] && diff "$work/expected" "$work/lines"; then
        echo "$label: 5 scenarios, 0 failures"
    else
        cat "$work/node"
        echo "FAIL $label: exit status $result, server exit status $status"
        failed=$((failed + 1))
    fi
}

# The peer's own tests, with every contract checked, and the programs.
if [ -n "${PROGRAMS-}" ]; then
    echo "Not run: the tests of the peer, because PROGRAMS names earlier builds"
else
    BIN=$bin SANITIZE=0 TESTS=1 sh "$build" checked "$here/peer" "$work/tests"
    if "$work/tests" > "$work/output"; then
        echo "The tests and examples of the peer that were run held"
    else
        cat "$work/output"
        echo "FAIL tests of the peer"
        failed=$((failed + 1))
    fi
    BIN=$bin SANITIZE=0 sh "$build" plain "$here/peer" "$work/peer"
    proofs=1
    [ "${SANITIZE:-0}" != 1 ] || proofs=0
    for name in server client; do
        BIN=$bin PROOFS=$proofs sh "$build" plain "$here/$name" "$work/$name" ws_io
        BIN=$bin SANITIZE=0 sh "$build" checked "$here/$name" "$work/$name-contracts" ws_io
    done
fi
sh "$here/../../tokio/conformance/make_certs.sh" "$work/tls" > "$work/certificates"

runs() {
    server_run 453 1 300 0
    server_run 253 2 100 1
    server_run 255 3 100 2
    server_run 5 1 0 3
    server_run 253 4 100 0 tls
    server_run 5 1 0 3 tls
    client_run 238 1 200
}

kind="plain build"
limit=4294967294
server=$work/server
client=$work/client
runs
node_run 0
node_run 1

kind="contracts checked"
limit=4096
server=$work/server-contracts
client=$work/client-contracts
runs
echo "Not run with contracts checked: the Node scenarios, whose messages are larger"

if [ -n "${ACTIX-}" ]; then
    kind="native build"
    limit=4294967294
    server=$ACTIX
    server_run 241 5 100 4
    server_run 241 6 100 4 tls
    node_run 4
else
    echo "Not run: mode 4 over actix_web, 2 runs of 241 cases and 5 Node scenarios (see NOTES.md)"
fi

if [ "$known" -ne 0 ]; then
    echo "Runs that are known to fail: $known (Known failures in NOTES.md)"
fi
echo "Runs failed: $failed"
[ "$((failed + known))" -eq 0 ]
