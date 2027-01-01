#!/bin/sh
# Run the reqwest client against scripted and independent servers.
#
# usage: run.sh [NAME_PART...]
#
# BIN names the directory with makoto-package, makoto-checked and makoto-seed
# (target/toolchain). The script builds client/, the driver, and peer/, a server
# written apart from the library. With a NAME_PART only the cases with that text
# in their name run. CHECKED=1 checks contracts while the driver runs and
# SANITIZE=1 adds the address and undefined behavior sanitizers. PROGRAMS names a
# directory with earlier builds. BOUNDED names a native build of bounded/, which
# the self-hosted compiler refuses. Without it one of the 125 cases does not run
# and the last line says so. OPENSSL, NODE and PYTHON name the independent
# peers. VERBOSE=1 prints every command and the driver's output.
#
# The expected statuses of three TLS refusals depend on the client's build, and
# the script prints which apply. LINKED_OPENSSL names the command of the OpenSSL
# that the client is linked with (the one pkg-config finds). NATIVE=1 says that
# PROGRAMS holds a client built by the native kamotsu.
#
# Every server listens on 127.0.0.1. The connect timeout cases dial 127.0.0.2,
# which macOS routes to lo0 and never answers. The certificates are made for
# the run and deleted with it.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
openssl=${OPENSSL:-openssl}
node=${NODE:-node}
python=${PYTHON:-python3}
for program in "$openssl" "$node" "$python"; do
    if ! command -v "$program" > /dev/null; then
        echo "$0: $program is not a program" >&2
        exit 1
    fi
done
work=$(mktemp -d "${TMPDIR:-/tmp}/reqwest.XXXXXXXX")
running=
finish() {
    # shellcheck disable=SC2086
    if [ -n "$running" ]; then kill $running 2> /dev/null || :; fi
    rm -rf "$work"
}
trap finish EXIT
trap 'exit 1' HUP INT TERM

fail() {
    echo "$0: $1" >&2
    exit 1
}

# Certificates without a SAN and partial wildcards: OpenSSL refuses them in the
# handshake (EPROTO), or in a native build tokio's name check does afterwards.
eproto=-100
[ "$(uname)" = Darwin ] || eproto=-71
nameless=$eproto
nameless_upgrade=$eproto
if [ "${NATIVE:-0}" = 1 ]; then
    if [ -z "${PROGRAMS:-}" ] || [ -z "${LINKED_OPENSSL:-}" ]; then fail "NATIVE=1 needs PROGRAMS and LINKED_OPENSSL"; fi
    nameless=-85
    nameless_upgrade=0
fi
# The name localhost. with its final dot: OpenSSL 4 refuses to look for it.
# OpenSSL 3 fails the handshake.
linked=${LINKED_OPENSSL:-$(pkg-config --variable=prefix openssl)/bin/openssl}
version=$("$linked" version) || fail "$linked is not an openssl command"
case $version in
"OpenSSL 3."*) dotted=$eproto ;;
"OpenSSL 4."*) dotted=-22 ;;
*) fail "no expected statuses for $version" ;;
esac
echo "Expected statuses: $nameless for a certificate without a usable name, $dotted for the name localhost. ($version)"

if [ -n "${BOUNDED:-}" ] && [ ! -x "$BOUNDED" ]; then fail "BOUNDED=$BOUNDED is not a program"; fi
build=$here/../../tokio/conformance/build.sh
if [ -n "${PROGRAMS:-}" ]; then
    client=$PROGRAMS/client
    peer=$PROGRAMS/peer
    names=$PROGRAMS/names
    if [ ! -x "$client" ] || [ ! -x "$peer" ] || [ ! -x "$names" ]; then
        fail "$PROGRAMS has no client, peer and names programs"
    fi
else
    client=$work/client
    peer=$work/peer
    names=$work/names
    mode=plain
    [ "${CHECKED:-0}" != 1 ] || mode=checked
    BIN=$bin sh "$build" "$mode" "$here/client" "$client"
    BIN=$bin SANITIZE=0 sh "$build" plain "$here/peer" "$peer"
    BIN=$bin SANITIZE=0 sh "$build" plain "$here/../../tokio/conformance/peer" "$names"
fi
pki=$work/pki
if ! PATH=$(dirname "$(command -v "$openssl")"):$PATH sh "$here/make_certs.sh" "$pki" > "$work/certs.log" 2>&1; then
    cat "$work/certs.log" >&2
    fail "make_certs.sh failed"
fi

# ---------------------------------------------------------------------------
# Running a case

passed=0
failed=0
chosen() { # NAME: whether the case was asked for
    [ -z "$parts" ] || printf '%s' "$1" | grep -qF -f "$work/parts"
}
try() { # NAME COMMAND...: a case passes when it adds no note
    title=$1
    shift
    if [ "$#" -eq 0 ]; then fail "the case $title has no command"; fi
    chosen "$title" || return 0
    : > "$work/notes"
    : > "$work/out"
    "$@"
    if [ -s "$work/notes" ]; then
        failed=$((failed + 1))
        echo "FAIL $title"
        sed 's/^/    /' "$work/notes"
        head -n 20 "$work/out" | cut -c 1-300 | sed 's/^/      /'
    else
        passed=$((passed + 1))
        echo "PASS $title"
    fi
}

note() { echo "$1" >> "$work/notes"; }

expect() { # NOTE COMMAND...
    text=$1
    shift
    "$@" || note "$text"
}

drive() { # SECONDS PROGRAM ARGUMENT...: run it, set `spent` in milliseconds
    most=$1
    shift
    from=$("$peer" clock)
    "$@" > "$work/out" 2>&1 &
    driver=$!
    while kill -0 "$driver" 2> /dev/null; do
        if [ $(($("$peer" clock) - from)) -gt $((most * 1000)) ]; then
            kill -9 "$driver"
            note "stopped after $most seconds"
            break
        fi
        sleep 0.02
    done
    wait "$driver" 2> /dev/null || :
    spent=$(($("$peer" clock) - from))
    if [ "${VERBOSE:-0}" = 1 ]; then
        echo "  \$ $*"
        head -n 40 "$work/out" | cut -c 1-300 | sed 's/^/    /'
    fi
}

send() { # NAME=VALUE...: the settings of the driver, see client/src/main.mkt
    how=one url='' method=GET ca=- cert=- key=- limit=1048576 timeout=10000 kind=none body=0 redirects=0
    count=1 gap=0 tasks=0 bearer=- header=- connect=0 extra=- profile=- idle=0 alt=- wall=120
    for setting in "$@"; do
        eval "${setting%%=*}=\${setting#*=}"
    done
    drive "$wall" "$client" "$how" "$url" "$method" "$ca" "$cert" "$key" "$limit" "$timeout" "$kind" "$body" "$redirects" \
        "$count" "$gap" "$tasks" "$bearer" "$header" "$connect" "$extra" "$profile" "$idle" "$alt"
}

# ---------------------------------------------------------------------------
# Checks of the driver's output

row() { grep -E '^(ok|err) ' "$work/out" | sed -n "$(($1 + 1))p"; }

rows() { grep -cE '^(ok|err) ' "$work/out" || :; }

get() { # ROW KEY: a value before the header, the URL and the body
    row "$1" | awk -v key="$2" '{
        for (i = 3; i < NF && $i !~ /^(header|url|body)$/; i += 2) if ($i == key) { print $(i + 1); exit }
    }'
}

stat() { awk -v key="$1" '$1 == "stats" { for (i = 2; i < NF; i += 2) if ($i == key) print $(i + 1) }' "$work/out"; }

is() { # ROW KEY VALUE
    got=$(get "$1" "$2")
    [ "$got" = "$3" ] || note "request $1: $2 is $got, expected $3"
}

counted() { # KEY VALUE: a counter of the pool
    got=$(stat "$1")
    [ "$got" = "$2" ] || note "the pool counts $1 $got, expected $2"
}

total() { # COUNT: this many answers
    got=$(rows)
    [ "$got" = "$1" ] || note "$got answers, expected $1"
}

tag() { # ROW ok|err
    line=$(row "$1")
    [ "${line%% *}" = "$2" ] || note "request $1: expected $2"
}

letters() { # ROW COUNT: the body is the pattern a to z
    is "$1" fnv "$("$peer" fnv "$2")"
}

good() { # STATUS [LENGTH [LETTERS]]: the first answer
    tag 0 ok
    is 0 status "$1"
    [ "$#" -lt 2 ] || is 0 len "$2"
    [ "$#" -lt 3 ] || letters 0 "$3"
}

bad() { # KIND [PHASE|- [STATUS]]: the first answer
    tag 0 err
    is 0 kind "$1"
    if [ "$#" -ge 2 ] && [ "$2" != - ]; then is 0 phase "$2"; fi
    if [ "$#" -ge 3 ]; then is 0 status "$3"; fi
}

took() { # LOW HIGH in milliseconds
    if [ -z "$spent" ] || [ "$spent" -lt "$1" ] || [ "$spent" -gt "$2" ]; then note "took $spent ms, expected $1 to $2"; fi
}

shown_header() { row "$1" | sed -n 's/^.* header \(.*\) url .*$/\1/p'; }
shown_url() { row "$1" | sed -n 's/^.* url \([^ ]*\) body .*$/\1/p'; }
output_has() { grep -qF -- "$1" "$work/out" || note "the driver did not print: $1"; }

# ---------------------------------------------------------------------------
# Servers

serve() { # NAME [CERT KEY [CLIENT_CA]]: sets NAME_port and NAME_control
    server=$1
    shift
    port=$("$peer" port)
    control=$("$peer" port)
    "$peer" serve "$port" "$control" "$@" > "$work/$server.log" 2>&1 &
    process=$!
    running="$running $process"
    tries=0
    while ! "$peer" ask "$control" counters > /dev/null; do
        kill -0 "$process" 2> /dev/null || fail "the server $server did not start"
        tries=$((tries + 1))
        [ "$tries" -le 200 ] || fail "the server $server does not answer"
        sleep 0.05
    done
    eval "${server}_port=$port ${server}_control=$control"
}

counter() { "$peer" ask "$1" counters | awk -v key="$2" '$1 == key { print $2 }'; } # CONTROL NAME

forget() { "$peer" ask "$plain_control" seen > /dev/null; }

look() { # [PATH]: the last request for PATH goes to $work/seen
    "$peer" ask "$plain_control" seen |
        awk -v path="${1:-}" 'BEGIN { RS = "" } {
            split($3, part, "?")
            if (path == "" || part[1] == path) block = $0
        } END { print block }' > "$work/seen"
}

saw() { grep -qxF -- "$1" "$work/seen" || note "the server did not see: $1"; }
unseen() { # FIELD
    if grep -q "^field $1:" "$work/seen"; then note "the server saw the field $1"; fi
}

serve plain
# `serve` sets these by name.
: "${plain_port:=} ${plain_control:=}"
base=http://127.0.0.1:$plain_port
: > "$work/parts"
parts=
for part in "$@"; do
    parts=1
    printf '%s\n' "$part" >> "$work/parts"
done

# ---------------------------------------------------------------------------
# Requests and framing

plain_get() {
    send url="$base/len?n=13" header=x-test
    good 200 13 13
    expect "header" [ "$(shown_header 0)" = "len 13" ]
}
try "plain http GET, Content-Length, header lookup" plain_get

shape() {
    forget
    send url="$base/echo?q=1" bearer=tok123
    look /echo
    good 200 4
    saw "request GET /echo?q=1 HTTP/1.1"
    saw "field authorization: Bearer tok123"
    saw "field accept: */*"
    saw "field host: 127.0.0.1:$plain_port"
    unseen content-length
    unseen user-agent
    expect "accept comes before host" \
        awk '/^field accept:/ { a = NR } /^field host:/ { h = NR } END { exit !(a && a < h) }' "$work/seen"
}
try "request shape: line, bearer, accept */*, host, no content-length for GET" shape

post_json() {
    forget
    send url="$base/echo" method=POST kind=json body=40
    look /echo
    good 200 4
    saw 'body {"d":"abcdefghijklmnopqrstuvwxyzabcdefghijklmn"}'
    saw "field content-type: application/json"
    saw "field content-length: 48"
}
try "POST json body: content-type application/json, content-length" post_json

post_form() {
    forget
    send url="$base/echo" method=POST kind=form body=5
    look /echo
    good 200 4
    saw 'body d=abcde&x+y=1%262'
    saw "field content-type: application/x-www-form-urlencoded"
}
try "POST form body: urlencoded pairs and content-type" post_form

put_large() {
    forget
    send url="$base/echo" method=PUT kind=raw body=3145745
    look /echo
    good 200 4
    saw "length 3145745"
    saw "pattern true"
}
try "PUT 3 MiB raw body written in pieces" put_large

fits() { # PATH COUNT LIMIT
    send url="$base$1$2" limit="$3"
    good 200 "$2" "$2"
}
exceeds() { # PATH COUNT LIMIT
    send url="$base$1$2" limit="$3"
    bad limit 5 -25
}
try "framing: Content-Length body at the limit" fits "/len?n=" 100000 100000
try "framing: Content-Length body one over the limit -> limit" exceeds "/len?n=" 100001 100000
try "framing: chunked body (extensions, trailer) at the limit" fits "/chunked?trailer=1&c=777&n=" 100000 100000
try "framing: chunked body one over the limit -> limit" exceeds "/chunked?c=777&n=" 100001 100000
try "framing: chunked body with many 1-byte chunks" fits "/chunked?c=1&n=" 5000 5000
try "framing: close-delimited body at the limit" fits "/close?n=" 50000 50000
try "framing: close-delimited body one over the limit -> limit" exceeds "/close?n=" 50001 50000
try "framing: empty body with limit 0" fits "/len?n=" 0 0

no_body() {
    for code in 204 304; do
        send url="$base/status?s=$code" count=2
        total 2
        for i in 0 1; do
            tag "$i" ok
            is "$i" status "$code"
            is "$i" len 0
        done
        is 1 reused true
    done
}
try "framing: 204 and 304 have no body and keep the connection" no_body

head_only() {
    send url="$base/len?n=500" method=HEAD count=2 header=content-length
    total 2
    for i in 0 1; do
        tag "$i" ok
        is "$i" len 0
        expect "content-length" [ "$(shown_header "$i")" = 500 ]
    done
    is 1 reused true
}
try "framing: HEAD reads no body despite Content-Length, connection reused" head_only

interim() { send url="$base/interim"; good 200 2; }
try "interim 100 and 103 responses are skipped" interim
switching() { send url="$base/switch"; bad protocol 4 -92; }
try "101 Switching Protocols is refused" switching
both_lengths() { send url="$base/clte"; bad protocol 4 -24; }
try "Content-Length with Transfer-Encoding is refused" both_lengths

extra_bytes() {
    send url="$base/extra" count=2
    total 2
    tag 0 ok
    tag 1 ok
    is 1 reused false
    counted opened 2
}
try "bytes after the message: connection not reused" extra_bytes

big_head() { send url="$base/bighead?n=500000"; bad limit 4 -1; }
try "response head over 417792 bytes -> limit" big_head
large_head() { send url="$base/bighead?n=300000"; good 200 0; }
try "response head of 300000 bytes is accepted" large_head
many_fields() {
    send url="$base/manyfields?n=100"
    good 200 0
    send url="$base/manyfields?n=101"
    bad limit 4 -3
}
try "100 response fields accepted, 101 -> limit" many_fields

truncated() { # WHERE PHASE
    send url="$base/trunc?at=$1"
    bad protocol "$2" -90
    is 0 sent true
}
for at in empty head; do
    try "truncated response ($at) -> protocol error, end of stream" truncated "$at" 4
done
for at in body chunk lastchunk; do
    try "truncated response ($at) -> protocol error, end of stream" truncated "$at" 5
done

malformed() { # KIND PHASE
    send url="$base/bad?k=$1"
    bad protocol "$2"
    expect "a negative status" [ "$(get 0 status)" -lt 0 ]
}
for part in status version garbage fieldname fold cl dupcl lf nul; do
    try "malformed response ($part) -> protocol error" malformed "$part" 4
done
for part in chunksize chunkcrlf; do
    try "malformed response ($part) -> protocol error" malformed "$part" 5
done
try "malformed response (te) -> protocol error" malformed te 4

# ---------------------------------------------------------------------------
# The connection pool

shared() {
    send url="$base/len?n=10" count=3
    total 3
    is 0 reused false
    is 1 reused true
    is 2 reused true
    counted opened 1
    counted reused 2
    counted returned 3
    counted idle 1
}
try "pool: three requests share one connection" shared

closing() {
    send url="$base/len?n=10&ka=0" count=2
    total 2
    is 0 reused false
    is 1 reused false
    counted opened 2
    counted closed 2
}
try "pool: \`connection: close\` responses are not pooled" closing

delimited() {
    send url="$base/close?n=10" count=2
    counted opened 2
    counted returned 0
}
try "pool: close-delimited responses are not pooled" delimited

stale() {
    send url="$base/closeafter" count=2 gap=300
    total 2
    tag 0 ok
    tag 1 ok
    is 1 reused false
    counted stale 1
    counted opened 2
    counted retried 0
}
try "pool: server closed the idle connection -> detected at checkout, new connection" stale

dropped() {
    send url="$base/dropnext" count=2 gap=100
    total 2
    tag 0 ok
    tag 1 err
    is 1 kind protocol
    is 1 status -90
    is 1 sent true
    counted retried 0
}
try "pool: connection closed after the request was written -> error, never retried" dropped

together() { # The outcome of the tasks
    awk -v key="$1" '$1 == "conc" { for (i = 2; i < NF; i += 2) if ($i == key) print $(i + 1) }' "$work/out"
}

crowd() {
    forget
    before=$(counter "$plain_control" requests)
    "$peer" ask "$plain_control" watch > /dev/null
    send url="$base/slow?n=1000&ms=3" how=conc tasks=64 count=20 wall=600
    "$peer" ask "$plain_control" rest > "$work/counters"
    after=$(awk '$1 == "requests" { print $2 }' "$work/counters")
    expect "1280 good answers" [ "$(together ok)" = 1280 ]
    expect "no error" [ "$(together err)" = 0 ]
    expect "the server saw $((after - before)) requests" [ $((after - before)) -eq 1280 ]
    expect "two exchanges on one connection" grep -qx "overlap 0" "$work/counters"
    expect "no connection was reused" [ "$(stat reused)" -gt 0 ]
}
try "pool: 64 concurrent callers, one pool, no connection used by two exchanges" crowd

expired_idle() {
    send url="$base/len?n=10" count=2 gap=600 idle=200
    total 2
    tag 0 ok
    tag 1 ok
    is 1 reused false
    counted stale 1
    counted opened 2
}
try "pool: idle timeout (200 ms): an expired idle connection is closed at checkout" expired_idle

fresh_idle() {
    send url="$base/len?n=10" count=2 gap=50 idle=5000
    total 2
    is 1 reused true
}
try "pool: within the idle timeout the connection is reused" fresh_idle

# A handle that leaked with each connection would use up the driver's table,
# which has 512 entries in its manifest and 127 in the self-hosted runtime.
sequential() { # PATH ok|err
    send url="$base$1" count=1500 wall=600
    total 1500
    odd=$(awk -v tag="$2" '/^(ok|err) / && ($1 != tag || (tag == "err" && $4 != "protocol")) { n++ } END { print n + 0 }' "$work/out")
    [ "$odd" -eq 0 ] || note "$odd unexpected answers"
    counted opened 1500
    counted idle 0
}
try "handles: 1500 sequential connections (closing responses) within 512 handles" sequential "/len?n=10&ka=0" ok
try "handles: 1500 sequential connections (truncated responses) within 512 handles" sequential "/trunc?at=body" err

bounded() {
    forget
    drive 600 "$BOUNDED" "$base/slow?n=100&ms=5" 64 5 8
    expect "320 good answers" [ "$(cat "$work/out")" = "ok 320" ]
    most=$(counter "$plain_control" most)
    [ "$most" -le 8 ] || note "$most requests at once"
}
held_back=0
case_name="pool: callers bounded by tokio's semaphore (8 of 64 at once)"
if [ -n "${BOUNDED:-}" ]; then
    try "$case_name" bounded
elif chosen "$case_name"; then
    echo "NOT RUN $case_name: set BOUNDED to a native build of bounded/"
    held_back=1
fi

# ---------------------------------------------------------------------------
# Redirects

post_302() {
    forget
    send url="$base/redirect?s=302&to=/echo" method=POST kind=json body=8 redirects=10 bearer=tok extra=cookie:c=1
    look /echo
    good 200 4
    is 0 redirects 1
    expect "final URL" [ "$(shown_url 0)" = "$base/echo" ]
    saw "request GET /echo HTTP/1.1"
    saw "length 0"
    unseen content-type
    unseen content-length
    saw "field authorization: Bearer tok"
    saw "field cookie: c=1"
    saw "field referer: $base/redirect?s=302&to=/echo"
}
try "redirect: 302 after POST -> GET without body or payload fields, same host keeps auth, referer" post_302

post_307() {
    forget
    send url="$base/redirect?s=307&to=/echo" method=POST kind=json body=8 redirects=10
    look /echo
    good 200 4
    saw "request POST /echo HTTP/1.1"
    saw 'body {"d":"abcdefgh"}'
    saw "field content-type: application/json"
}
try "redirect: 307 keeps method and body" post_307

put_kept() { # STATUS LETTERS
    forget
    send url="$base/redirect?s=$1&to=/echo" method=PUT kind=raw body="$2" redirects=10
    look /echo
    good 200 4
    saw "request PUT /echo HTTP/1.1"
    saw "length $2"
    saw "pattern true"
}
try "redirect: 308 keeps method and body" put_kept 308 100
try "redirect: 301 after PUT keeps method and body" put_kept 301 10

head_303() {
    forget
    send url="$base/redirect?s=303&to=/echo" method=HEAD redirects=10
    look /echo
    good 200 0
    saw "request HEAD /echo HTTP/1.1"
}
try "redirect: 303 after HEAD stays HEAD" head_303

put_303() {
    forget
    send url="$base/redirect?s=303&to=/echo" method=PUT kind=raw body=10 redirects=10
    look /echo
    good 200 4
    saw "request GET /echo HTTP/1.1"
    saw "length 0"
}
try "redirect: 303 after PUT -> GET" put_303

# 127.0.0.1 -> localhost -> localhost: once a hop crossed hosts the sensitive
# fields stay dropped. reqwest sends them again in the third request, see
# NOTES.md.
cross_host() {
    forget
    send url="$base/redirect?s=302&to=http%3A//localhost%3A$plain_port/redirect%3Fs%3D302%26to%3D/echo" \
        redirects=10 bearer=tok extra=cookie:c=1
    good 200 4
    "$peer" ask "$plain_control" seen | awk 'BEGIN { RS = "" } { print > (dir "/hop" NR) }' dir="$work"
    for hop in 1 2 3; do
        if [ ! -s "$work/hop$hop" ]; then note "no request $hop"; return 0; fi
    done
    cp "$work/hop1" "$work/seen"
    saw "field authorization: Bearer tok"
    for hop in 2 3; do
        cp "$work/hop$hop" "$work/seen"
        unseen authorization
        unseen cookie
    done
    saw "field host: localhost:$plain_port"
}
try "redirect: cross-host hop drops authorization and cookie, sticky for later hops" cross_host

ten_hops() {
    send url="$base/hops?n=10" redirects=10
    good 200 4
    is 0 redirects 10
    send url="$base/hops?n=11" redirects=10
    bad redirect - -93
}
try "redirect: 10 redirects followed, the 11th is an error (Policy::limited(10))" ten_hops

no_hops() {
    send url="$base/redirect?s=302&to=/echo" redirects=0 header=location
    good 302 0
    expect "location" [ "$(shown_header 0)" = /echo ]
}
try "redirect: limit 0 (Policy::none) returns the 302" no_hops
no_location() { send url="$base/redirect?s=302" redirects=10; good 302 0; }
try "redirect: 302 without Location is returned" no_location
refused_location() { send url="$base/redirect?s=302&to=$1" redirects=10; bad redirect - -94; }
try "redirect: relative-path Location is refused (documented difference)" refused_location echo
try "redirect: non-http(s) Location is an error" refused_location ftp%3A//127.0.0.1/x

moved_body() {
    send url="$base/redirectbody?s=302&to=/len%3Fn%3D3" redirects=10 count=2
    total 2
    for i in 0 1; do
        tag "$i" ok
        is "$i" len 3
    done
}
try "redirect: a redirect's body is not read; chain completes" moved_body

# ---------------------------------------------------------------------------
# Timeouts and profiles

stalled() { # WHERE PHASE
    send url="$base/stall?at=$1" timeout=1000
    bad timeout "$2"
    took 950 6000
}
try "timeout: server stalls before the response head" stalled head 4
try "timeout: server stalls inside a Content-Length body" stalled body 5
try "timeout: server stalls inside a chunk" stalled chunk 5

unread() {
    send url="$base/stall?at=write" method=POST kind=raw body=62914560 limit=16 timeout=1500
    bad timeout 3
    # Making the body takes longer than the timeout in a sanitizer build.
    spent=$(awk '$1 == "time" { print $3 }' "$work/out")
    took 1400 8000
}
try "timeout: server stops reading while the body is written" unread

# On Linux all of 127/8 is local, so these cases see a refusal there.
unanswered() { # LOW HIGH SETTING...
    low=$1
    high=$2
    shift 2
    if ! "$peer" drops; then note "127.0.0.2 answers on this host"; return 0; fi
    send url=http://127.0.0.2:9/ "$@"
    bad timeout 1
    took "$low" "$high"
}
try "timeout: connect never answered (127.0.0.2 on lo0), total timeout 1 s" unanswered 950 6000 timeout=1000
try "timeout: connect_timeout (500 ms) shorter than the total timeout" unanswered 450 5000 timeout=10000 connect=500
try "profile fi_time_anchor: connect_timeout 500 ms" unanswered 450 5000 profile=fi_time_anchor

silent_tls() {
    port=$("$peer" port)
    "$peer" hold "$port" &
    holder=$!
    running="$running $holder"
    sleep 0.3
    send url="https://localhost:$port/" ca="$pki/ca.pem" timeout=1000
    kill "$holder" 2> /dev/null || :
    bad timeout 2
    took 950 6000
}
try "timeout: TLS handshake never answered" silent_tls

no_listener() { send url="http://127.0.0.1:$("$peer" port)/" timeout=2000; bad connect 1 -61 -111; }
try "connect refused -> connect error" no_listener

early() {
    send url="$base/early" method=POST kind=raw body=8388608 limit=64 timeout=10000
    good 413 4
    expect "body" [ "$(row 0 | sed 's/^.* body //')" = nope ]
}
try "early response: server answers 413 before reading the body" early

anchor() {
    send url="$base/stall?at=head" profile=fi_time_anchor timeout=0
    bad timeout 4
    took 1900 7000
}
try "profile fi_time_anchor: one 2 s deadline for the exchange" anchor
following() {
    send url="$base/redirect?s=302&to=/echo" profile=fi_http
    good 200 4
    is 0 redirects 1
}
try "profile fi_http: follows redirects (Policy::limited(10))" following
staying() { send url="$base/redirect?s=307&to=/echo" profile=default redirects=10; good 307 0; }
try "default configuration follows no redirect" staying

# ---------------------------------------------------------------------------
# TLS

for leaf in server wrong expired cnonly wild partial trailing rogue; do
    serve "$leaf" "$pki/$leaf.pem" "$pki/$leaf.key"
done
serve mutual "$pki/server.pem" "$pki/server.key" "$pki/ca.pem"
# `serve` sets these by name.
: "${server_port:=} ${server_control:=} ${wrong_port:=} ${expired_port:=} ${cnonly_port:=} ${wild_port:=}"
: "${partial_port:=} ${trailing_port:=} ${rogue_port:=} ${mutual_port:=}"
trusted=$pki/ca.pem

tls() { # HOST PORT SETTING...
    host=$1
    port=$2
    shift 2
    send url="https://$host:$port/len?n=5" ca="$trusted" "$@"
}
refuses() { # KIND PHASE STATUS HOST PORT SETTING...
    kinds=$1
    phases=$2
    codes=$3
    shift 3
    tls "$@"
    if [ "$codes" = - ]; then bad "$kinds" "$phases"; else bad "$kinds" "$phases" "$codes"; fi
}
before_connect() { # KIND PHASE STATUS HOST SETTING...: no connection to the server
    opened=$(counter "$server_control" connections)
    kinds=$1
    phases=$2
    codes=$3
    name=$4
    shift 4
    refuses "$kinds" "$phases" "$codes" "$name" "$server_port" "$@"
    expect "a connection was made" [ "$(counter "$server_control" connections)" = "$opened" ]
}

named() {
    tls localhost "$server_port" count=2
    good 200 5 5
    total 2
    is 1 reused true
}
try "tls: private CA, DNS name verified, connection reused" named
accepts() { tls "$@"; good 200 5; }
try "tls: private CA, IP address SAN verified" accepts 127.0.0.1 "$server_port"
try "tls: certificate for another name fails closed" refuses tls 2 - localhost "$wrong_port"
try "tls: certificate from an untrusted CA fails closed" refuses tls 2 - localhost "$server_port" ca="$pki/other-ca.pem"
try "tls: expired certificate fails closed" refuses tls 2 - localhost "$expired_port"

hasty() { # COUNT [close]: a server that answers before it reads the request
    port=$("$peer" port)
    "$peer" early "$port" "$pki/server.pem" "$pki/server.key" "$@" > "$work/hasty" &
    server=$!
    running="$running $server"
    # Bytes that are no TLS record end the handshake. They only show that the
    # server listens.
    until "$peer" ask "$port" not-a-tls-record > /dev/null; do
        if ! kill -0 "$server" 2> /dev/null; then fail "the early server stopped"; fi
        sleep 0.1
    done
}
answered_first() {
    hasty 20 close
    tls localhost "$port" count=20
    total 20
    odd=$(awk '/^(ok|err) / && !/^ok [0-9]+ status 408 len 5 .* reused false .* body early$/ { n++ } END { print n + 0 }' "$work/out")
    [ "$odd" -eq 0 ] || note "$odd unexpected answers"
    counted opened 20
    counted reused 0
}
try "tls: a response sent before the request (408, connection: close) is returned, each on a new connection" answered_first
answered_large() {
    hasty 1
    tls localhost "$port" method=POST kind=raw body=62914560 timeout=60000
    good 408 5
    counted opened 1
    counted returned 0
    wait "$server" || note "the server failed"
    got=$(cat "$work/hasty")
    [ "${got:-1048576}" -lt 1048576 ] || note "the server received $got bytes, expected less than 1048576"
}
try "tls: a response sent before the request: a large body is not sent, connection not pooled" answered_large

no_roots() {
    opened=$(counter "$server_control" connections)
    tls localhost "$server_port" ca="$pki/empty.pem"
    output_has "config err"
    output_has "kind invalid"
    output_has "status -81"
    expect "a connection was made" [ "$(counter "$server_control" connections)" = "$opened" ]
}
try "tls: empty trust list refused at configuration (no fallback to the host store)" no_roots
try "tls: a plain-http client refuses https before connecting" before_connect invalid 0 -99 localhost ca=-
try "tls: certificate whose only name is the subject CN is refused (webpki; OpenSSL accepts)" \
    refuses tls 2 "$nameless" localhost "$cnonly_port"

refused_many() {
    tls localhost "$cnonly_port" count=1500 wall=900
    total 1500
    odd=$(awk -v status="$nameless" '/^(ok|err) / && !($1 == "err" && $4 == "tls" && $8 == status) { n++ } END { print n + 0 }' "$work/out")
    [ "$odd" -eq 0 ] || note "$odd unexpected answers"
    counted opened 0
}
try "handles: 1500 TLS connections refused by the name check within 512 handles" refused_many
try "tls: CN-only certificate and an IP URL is refused" refuses tls 2 - 127.0.0.1 "$cnonly_port"
try "tls: partial wildcard f*.a.localhost refused for foo.a.localhost (webpki; OpenSSL accepts)" \
    refuses tls 2 "$nameless" foo.a.localhost "$partial_port"
try "tls: trailing-dot host localhost.: the url layer refuses it (-98) before connecting (rustls accepts it)" \
    before_connect invalid 0 -98 localhost.

upgrade() { # HOST PORT CA LINE...: tokio's tls_client_handle on its own
    host=$1
    port=$2
    roots=$3
    shift 3
    drive 60 "$client" rawtls "$host" "$port" "$roots"
    for line in "$@"; do
        grep -Eqx -- "$line" "$work/out" || note "the driver did not print: $line"
    done
}
try "tls: trailing-dot host one layer down: OpenSSL in the host refuses localhost. (-100), tokio's names would accept it" \
    upgrade localhost. "$server_port" "$trusted" "upgrade err kind 3 status $dotted" "close after err -9"
try "ownership: tls_client_handle Ok returns the same handle; one close 0, a second close -9" \
    upgrade localhost "$server_port" "$trusted" "upgrade ok same_handle true" "close 0" "close again -9"
try "ownership: after a refused upgrade, CN-only leaf (tokio's name check), the handle is already closed (close -9)" \
    upgrade localhost "$cnonly_port" "$trusted" "upgrade err kind 3 status $nameless_upgrade" "close after err -9"
try "ownership: after a refused upgrade, expired leaf (OpenSSL), the handle is already closed (close -9)" \
    upgrade localhost "$expired_port" "$trusted" "upgrade err kind 3 status $eproto" "close after err -9"
try "ownership: after a refused upgrade, empty trust list (refused before the handshake), the handle is already closed (close -9)" \
    upgrade localhost "$server_port" "$pki/empty.pem" "upgrade err kind 4 status -22" "close after err -9"

between() { # HOST PORT KIND PHASE STATUS: every second request fails
    tls localhost "$server_port" count=5 alt="https://$1:$2/len?n=5"
    total 5
    for i in 1 3; do
        tag "$i" err
        is "$i" kind "$3"
        is "$i" phase "$4"
        [ "$5" = - ] || is "$i" status "$5"
    done
    for i in 0 2 4; do tag "$i" ok; done
    is 0 reused false
    is 2 reused true
    is 4 reused true
    counted opened 1
    counted reused 2
    counted stale 0
}
try "pool: handshake failure (name refusal) between requests leaves the pooled connection usable" \
    between localhost "$cnonly_port" tls 2 "$nameless"
try "pool: handshake failure (OpenSSL refusal (expired)) between requests leaves the pooled connection usable" \
    between localhost "$expired_port" tls 2 -
try "pool: handshake failure (untrusted CA) between requests leaves the pooled connection usable" \
    between localhost "$rogue_port" tls 2 -
try "pool: handshake failure (host refused before connecting) between requests leaves the pooled connection usable" \
    between -a.localhost "$server_port" invalid 0 -88

try "tls: certificate naming localhost. (trailing dot) refused for localhost (OpenSSL and webpki)" \
    refuses tls 2 - localhost "$trailing_port"
for name in -a.localhost a-.localhost; do
    try "tls: host $name (not a DNS name under webpki; the url parser accepts it) refused before connecting" \
        before_connect invalid 0 -88 "$name"
done
try "tls: wildcard *.a.localhost accepted for foo.a.localhost" accepts foo.a.localhost "$wild_port"
try "tls: wildcard *.a.localhost refused for a.localhost" refuses tls 2 - a.localhost "$wild_port"
try "tls: wildcard *.a.localhost refused for x.foo.a.localhost" refuses tls 2 - x.foo.a.localhost "$wild_port"

mutual_good() {
    tls localhost "$mutual_port" cert="$pki/client.pem" key="$pki/client.key" count=2
    good 200 5
    total 2
    is 1 reused true
}
try "mtls: client certificate accepted" mutual_good
raced=0
mutual_bad() {
    tls localhost "$mutual_port" "$@"
    bad tls - "$eproto"
    if [ "$(get 0 kind) $(get 0 status)" = "io -32" ]; then raced=1; fi
}
try "mtls: missing client certificate is reported as a TLS error" mutual_bad
try "mtls: client certificate from another CA is reported as a TLS error" \
    mutual_bad cert="$pki/rogue.pem" key="$pki/rogue.key"

lone_certificate() {
    send url="https://localhost:$server_port/" ca="$trusted" cert="$pki/client.pem"
    output_has "config err"
    output_has "kind invalid"
    output_has "-82"
}
try "tls config: certificate without key refused before any connection" lone_certificate
gateway() {
    send url="https://localhost:$mutual_port/redirect?s=302&to=/echo" ca="$trusted" cert="$pki/client.pem" \
        key="$pki/client.key" profile=gateway_mtls
    good 302 0
}
try "profile gateway_mtls: client certificate presented, 302 returned (Policy::none)" gateway
anonymous_gateway() {
    send url="https://localhost:$mutual_port/" ca="$trusted" profile=gateway_mtls
    output_has "config err"
    output_has "status -82"
}
try "profile gateway_mtls: no client certificate refused at configuration" anonymous_gateway

# ---------------------------------------------------------------------------
# Server names: tokio's tls_names, which reqwest calls, against webpki's rules.
# The codes are 0 match, -1 no SAN, -2 mismatch, -3 malformed, -4 two SANs and
# -5 bad reference.

mkdir "$work/names.d"
"$names" reqwest "$work/names.d" || fail "the name cases were not written"
# The files that the Python model at revision 924fb0a69 made.
cat > "$work/names.sums" << 'SUMS'
63e005066f740de3562c2de51fa6db2b3bc15b5c637d9bc79a6cf7daa525ecdc  pairs
d284f34805411466a2effa22d0c3eae357b7b621e9985e75ca87cf2792a95b1b  pairs.want
0fb9f9786486e67eec54a4818b431c2cfd550817b30fff2391fb5b99561ed90f  long
65d821412c99d522568d9748e4a7dbd4c982a8f6418ac00e68e06c6bf27010fb  long.want
6e50179d1283c910073f0b05805192242ace2150f9c20d4f2024e19a4e9fa81b  labelled
bb676b2e69d5ec9473c90a6b606c5915c4935177646b96b6eb68932412183093  synthetic
SUMS
if ! (cd "$work/names.d" && shasum -a 256 -c "$work/names.sums") > "$work/names.log" 2>&1; then
    grep -v ': OK$' "$work/names.log" >&2
    fail "the name cases differ from their digests"
fi

verdict() { # FILE HOST WANT NAME
    drive 60 "$client" names "$1" "$2"
    printf 'names %s\n' "$3" | cmp -s - "$work/out" || note "$4: expected $3, got $(cat "$work/out")"
}

real_names() {
    while read -r file host want; do
        verdict "$pki/$file.der" "$host" "$want" "$file $host"
    done << 'ROWS'
server localhost 0
server LocalHost 0
server localhost. 0
server 127.0.0.1 -5
server -a.localhost -5
wrong localhost -2
cnonly localhost -1
cnonly localhost. -1
wild foo.a.localhost 0
wild foo.a.localhost. 0
wild a.localhost -2
wild x.foo.a.localhost -2
partial foo.a.localhost -2
partial f.a.localhost -2
multi two.example.test 0
multi one.test 0
multi y.test -2
ipsan localhost -2
trailing localhost -2
trailing localhost. -2
ROWS
}
try "names: certificates made by openssl (CN-only, wildcard, partial wildcard, SAN shapes)" real_names

synthetic_names() {
    lines=0
    while IFS='|' read -r file host want about; do
        verdict "$work/names.d/$file" "$host" "$want" "$about"
        lines=$((lines + 1))
    done < "$work/names.d/synthetic"
    [ "$lines" -eq 33 ] || note "$lines certificates, expected 33"
}
try "names: synthetic DER (duplicate SAN, malformed lengths, skipped entries)" synthetic_names

labelled_names() {
    lines=0
    while IFS='|' read -r presented reference want; do
        drive 60 "$client" dnsid "$presented" "$reference"
        answer=false
        [ "$want" != T ] || answer=true
        [ "$(cat "$work/out")" = "dnsid $answer" ] || note "$presented / $reference: expected $answer"
        lines=$((lines + 1))
    done < "$work/names.d/labelled"
    [ "$lines" -eq 39 ] || note "$lines pairs, expected 39"
}
try "names: labelled webpki pairs (tokio's dns_id_matches and the model both agree with the labels)" labelled_names

random_names() { # FILE COUNT TRUE
    drive 300 "$client" dnsbatch "$work/names.d/$1"
    [ "$(wc -l < "$work/names.d/$1.want")" -eq "$2" ] || note "the corpus does not have $2 pairs"
    [ "$(grep -c T "$work/names.d/$1.want")" -eq "$3" ] || note "the model does not accept $3 pairs"
    cmp "$work/out" "$work/names.d/$1.want" > "$work/difference" 2>&1 || note "$(head -n 1 "$work/difference")"
}
try "names: 20000 random pairs, tokio's dns_id_matches against the webpki model" random_names pairs 20000 791
try "names: 60000 random pairs (labels up to 64 bytes, names near 253 bytes, trailing dots, case) against the model" \
    random_names long 60000 4053

# ---------------------------------------------------------------------------
# Independent servers

s_server() { # ARGUMENT...: one connection, sets `port`
    port=$("$peer" port)
    "$openssl" s_server -accept "127.0.0.1:$port" -cert "$pki/server.pem" -key "$pki/server.key" -www -naccept 1 \
        "$@" > "$work/s_server" 2>&1 < /dev/null &
    process=$!
    running="$running $process"
    tries=0
    while ! grep -q ACCEPT "$work/s_server"; do
        tries=$((tries + 1))
        if [ "$tries" -gt 300 ] || ! kill -0 "$process" 2> /dev/null; then
            note "s_server did not start: $(tail -n 1 "$work/s_server")"
            return 0
        fi
        sleep 0.05
    done
}
end_s_server() { kill "$process" 2> /dev/null || :; }

openssl_13() {
    s_server -tls1_3
    send url="https://localhost:$port/" ca="$trusted"
    end_s_server
    good 200
}
try "openssl s_server -tls1_3 -www (HTTP/1.0, close-delimited)" openssl_13
openssl_12() {
    s_server -tls1_2
    send url="https://localhost:$port/" ca="$trusted"
    end_s_server
    bad tls 2
}
try "openssl s_server -tls1_2 only: refused (the host offers TLS 1.3 only)" openssl_12
openssl_mutual() {
    s_server -tls1_3 -Verify 1 -CAfile "$trusted"
    send url="https://localhost:$port/" ca="$trusted" cert="$pki/client.pem" key="$pki/client.key"
    end_s_server
    good 200
    s_server -tls1_3 -Verify 1 -CAfile "$trusted"
    send url="https://localhost:$port/" ca="$trusted"
    end_s_server
    bad tls
}
try "openssl s_server -Verify 1: with and without a client certificate" openssl_mutual

start() { # FILE PATTERN COMMAND...: a server that prints its ports first
    file=$work/$1
    pattern=$2
    shift 2
    "$@" > "$file" 2>&1 &
    process=$!
    running="$running $process"
    tries=0
    while ! grep -q "$pattern" "$file"; do
        tries=$((tries + 1))
        if [ "$tries" -gt 300 ] || ! kill -0 "$process" 2> /dev/null; then
            cat "$file" >&2
            fail "$1 did not start"
        fi
        sleep 0.05
    done
}

mkdir "$work/files"
awk 'BEGIN { for (i = 0; i < 7000; i++) printf "%c", 97 + i % 26 }' > "$work/files/f.txt"
start python '^ports ' "$python" -I "$here/python_server.py" "$pki/server.pem" "$pki/server.key" "$work/files"
read -r _ echo_port files_port < "$work/python"
three_kept() {
    total 3
    is 0 reused false
    is 1 reused true
    is 2 reused true
}
python_get() { send url="https://localhost:$echo_port/x" ca="$trusted" count=3; good 200 23; three_kept; }
try "interop: Python http.server (HTTP/1.1) over ssl, keep-alive" python_get
python_post() {
    send url="https://localhost:$echo_port/x" method=POST kind=raw body=100000 ca="$trusted" limit=100000
    good 201 100000 100000
}
try "interop: Python http.server POST 100000 bytes echoed" python_post
python_file() {
    send url="https://localhost:$files_port/f.txt" ca="$trusted" count=2
    good 200 7000 7000
    total 2
    tag 1 ok
}
try "interop: Python SimpleHTTPRequestHandler (HTTP/1.0) over ssl" python_file

start node '^port ' "$node" "$here/node_server.js" "$pki/server.pem" "$pki/server.key"
read -r _ node_port < "$work/node"
node_post() {
    send url="https://localhost:$node_port/j" method=POST kind=json body=30 ca="$trusted" bearer=nodetok count=3
    good 200
    three_kept
}
try "interop: Node https server, POST json, keep-alive" node_post
node_chunked() {
    send url="https://localhost:$node_port/chunked" ca="$trusted" limit=60000
    good 200 50000
    # The FNV-1a hash of 50000 letters x.
    is 0 fnv 1209251077
}
try "interop: Node https server, chunked response" node_chunked
node_limit() { send url="https://localhost:$node_port/chunked" ca="$trusted" limit=49999; bad limit 5 -25; }
try "interop: Node chunked response over the limit -> limit" node_limit

if [ "$raced" = 1 ]; then
    echo 'A refused client certificate came back as io -32: see "Refused client certificates" in reqwest/NOTES.md'
fi
echo "$passed passed, $failed failed, $held_back not run"
[ "$failed" -eq 0 ] || exit 1
if [ -z "$parts" ] && [ "$((passed + held_back))" -ne 125 ]; then fail "$passed cases, expected 125"; fi
[ "$passed" -gt 0 ] || fail "no case has such a name"
