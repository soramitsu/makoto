#!/bin/sh
# Play the HTTP cases against the demo server.
#
# usage: drive.sh DEMO PEER [fast]
#
# DEMO is the program built from demo/ and PEER the one from peer/. `fast`
# leaves out the three cases that wait five seconds. CURL names the curl to use.
# Every connection goes to 127.0.0.1.
set -eu
usage() {
    echo "usage: $0 DEMO PEER [fast]" >&2
    exit 2
}
[ "$#" -eq 2 ] || [ "$#" -eq 3 ] || usage
demo=$1
peer=$2
extent=${3:-all}
case $extent in
all) want=92 ;;
fast) want=89 ;;
*) usage ;;
esac
for program in "$demo" "$peer"; do
    if [ ! -x "$program" ]; then
        echo "$0: $program is not a program" >&2
        exit 1
    fi
done
curl=${CURL:-/usr/bin/curl}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/actix-web.XXXXXXXX")
# shellcheck source=server.sh
. "$here/server.sh"
trap 'drop_server; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
: > "$work/results"

# Print one PASS or FAIL line, with the failed checks in $work/notes.
report() { # NAME
    if [ -s "$work/notes" ]; then
        echo "FAIL $1"
        cat "$work/notes"
    else
        echo "PASS $1"
    fi | tee -a "$work/results"
    : > "$work/notes"
}

expect() { # NOTE COMMAND...
    note=$1
    shift
    "$@" || echo "      $note" >> "$work/notes"
}

play() { # COMMAND [ARGUMENT]
    command=$1
    shift
    status=0
    "$peer" "$command" "$port" "$@" > "$work/played" || status=$?
    cat "$work/played"
    cat "$work/played" >> "$work/results"
    # A failed case has its own line. Anything else is a crash.
    if [ "$status" -ne 0 ] && ! { [ "$status" -eq 1 ] && grep -q '^FAIL ' "$work/played"; }; then
        echo "      exit status $status" > "$work/notes"
        report "$command peer crashed"
    fi
}

fetch() { # OUTPUT ARGUMENT...
    output=$1
    shift
    fetched=0
    "$curl" -q -s --noproxy '*' --max-time 20 "$@" > "$work/$output" || fetched=$?
}

repeated() { # BYTE COUNT
    awk -v byte="$1" -v count="$2" 'BEGIN { for (i = 0; i < count; i++) printf "%s", byte }'
}

says() { # FILE TEXT
    printf '%s' "$2" | cmp -s - "$work/$1"
}

curl_cases() {
    base=http://127.0.0.1:$port
    origin=https://niue-gateway.soramitsu.io
    : > "$work/notes"
    fetch out -o /dev/null -w '%{http_code}' "$base/healthz"
    expect "healthz: curl exited with $fetched" [ "$fetched" -eq 0 ]
    expect "healthz" says out 200
    fetch out -o /dev/null -w '%{http_code}' -X POST "$base/healthz"
    expect "POST healthz" says out 404
    fetch out -H 'Content-Type: application/json' --data-binary '{"c":1}' "$base/v1/auth/session"
    expect "JSON echo" says out '{"c":1}'
    fetch out -i --http1.0 "$base/healthz"
    expect "HTTP/1.0" [ "$(head -c 12 "$work/out")" = "HTTP/1.0 200" ]
    fetch out -i -X OPTIONS -H "Origin: $origin" -H 'Access-Control-Request-Method: PUT' "$base/v1/niue/retail-limit-policy"
    expect "preflight status" [ "$(head -c 12 "$work/out")" = "HTTP/1.1 200" ]
    expect "preflight origin" grep -qF "access-control-allow-origin: $origin" "$work/out"
    fetch out -N "$base/__demo/stream?n=50&size=1000"
    expect "stream length" [ "$(wc -c < "$work/out")" -eq 50000 ]
    repeated x 3000 > "$work/upload"
    fetch out -H 'Transfer-Encoding: chunked' -X PUT --data-binary "@$work/upload" "$base/v1/niue/retail-limit-policy"
    expect "chunked upload" cmp -s "$work/upload" "$work/out"
    fetch out -o /dev/null -w '%{http_code} %{num_connects}' "$base/healthz" "$base/nope" "$base/healthz"
    # Without another -o the second and third body go to the output. They are empty.
    expect "connection reuse" says out '200 1404 0200 0'
    report "curl gateway: status codes, JSON, HTTP/1.0, preflight, stream, chunked upload, connection reuse"
}

clean_exit() { # MODE
    expect "exit status $ended" [ "$ended" -eq 0 ]
    expect "no graceful stop" grep -q 'stopped graceful true' "$work/server.$1"
}

: > "$work/notes"
for mode in g c v; do
    start_server "$mode"
    case $mode in
    g)
        play gateway "$extent"
        curl_cases
        play concurrent
        ;;
    c) play core ;;
    v) play vault ;;
    esac
    stop_server
    clean_exit "$mode"
    report "$mode server stopped cleanly"
    echo "    $(tail -n 1 "$work/server.$mode")"
done

start_server g
expect "the peer failed" "$peer" graceful "$port" > "$work/graceful"
cat "$work/graceful" >> "$work/notes"
await_server
clean_exit g
expect "still accepting after the stop" "$peer" silent "$port"
report "g graceful stop: in-flight finished, idle closed, exit 0"
echo "    $(tail -n 1 "$work/server.g")"

passed=$(grep -c '^PASS ' "$work/results" || :)
failed=$(grep -c '^FAIL ' "$work/results" || :)
echo "passed $passed, failed $failed"
if [ "$passed" -ne "$want" ] || [ "$failed" -ne 0 ]; then
    echo "$0: $want cases must pass" >&2
    exit 1
fi
