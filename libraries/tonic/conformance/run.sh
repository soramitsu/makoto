#!/bin/sh
# Run the tonic client against the HTTP/2 server of Node on 127.0.0.1.
#
# usage: run.sh [--leak CALLS]
#
# BIN names the directory with makoto-package, makoto-checked and makoto-seed
# (target/toolchain). The script builds client/, the driver that makes the
# calls, and cases/, which prints the driver's commands and checks its answers.
# CHECKED=1 checks contracts while the driver runs. SANITIZE=1 adds the address
# and undefined behavior sanitizers and leaves out loop invariants and proof
# blocks: a recursive one of sha2 needs more stack than a thread has then.
# PROGRAMS names a directory with earlier builds. OPENSSL and NODE name the
# programs to use.
#
# --leak adds CALLS echo calls and CALLS / 5 calls on connections that the
# server keeps ending. It watches the memory and the open files of the driver.
set -eu
usage() {
    echo "usage: $0 [--leak CALLS]" >&2
    exit 2
}
leak=0
if [ "$#" -gt 0 ]; then
    [ "$#" -eq 2 ] && [ "$1" = --leak ] || usage
    leak=$2
    case $leak in
    ''|*[!0-9]*) usage ;;
    esac
    [ "$leak" -ge 100 ] || usage
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
node=${NODE:-node}
openssl=${OPENSSL:-openssl}
for program in "$node" "$openssl"; do
    if ! command -v "$program" > /dev/null; then
        echo "$0: $program is not a program, set NODE or OPENSSL" >&2
        exit 1
    fi
done
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/tonic.XXXXXXXX")
server=
driver=
finish() {
    if [ "$?" -ne 0 ] && [ -s "$work/errors" ]; then cat "$work/errors" >&2; fi
    if [ -n "$driver" ]; then kill "$driver" 2> /dev/null || :; fi
    if [ -n "$server" ]; then kill "$server" 2> /dev/null || :; fi
    rm -rf "$work"
}
trap finish EXIT
trap 'exit 1' HUP INT TERM
trap 'fail "the driver stopped"' PIPE

fail() {
    echo "$0: $1" >&2
    exit 1
}

build=$here/../../tokio/conformance/build.sh
if [ -n "${PROGRAMS:-}" ]; then
    client=$PROGRAMS/client
    cases=$PROGRAMS/cases
    if [ ! -x "$client" ] || [ ! -x "$cases" ]; then fail "$PROGRAMS has no client and cases programs"; fi
else
    client=$work/client
    cases=$work/cases
    kind=plain
    [ "${CHECKED:-0}" != 1 ] || kind=checked
    proofs=1
    [ "${SANITIZE:-0}" != 1 ] || proofs=0
    BIN=$bin PROOFS=$proofs sh "$build" "$kind" "$here/client" "$client"
    BIN=$bin SANITIZE=0 sh "$build" checked "$here/cases" "$cases"
fi
PATH=$(dirname "$(command -v "$openssl")"):$PATH sh "$here/make_certs.sh" "$work/pki"
pki=$work/pki

# The server answers `stats` with one line of JSON.
mkfifo "$work/ask"
"$node" "$here/server.js" "$pki" localhost < "$work/ask" > "$work/server" 2>&1 &
server=$!
exec 4> "$work/ask"

pause() { # What to do when 60 seconds have passed: a message
    kill -0 "$server" 2> /dev/null || fail "the server stopped"
    waited=$((waited + 1))
    [ "$waited" -le 1200 ] || fail "$1"
    sleep 0.05
}

waited=0
while ! grep -q '^PORTS ' "$work/server"; do pause "the server did not start"; done
port_of() { sed -n "s/^PORTS.* $1=\([0-9]*\).*/\1/p" "$work/server"; }
main=$(port_of main)
alpn=$(port_of alpn)
stall=$(port_of stall)

lines() { grep -c '^STATS ' "$work/server" || :; }

ask() { # Read the counters of the server into $work/stats
    seen=$(lines)
    echo stats >&4
    waited=0
    while [ "$(lines)" -le "$seen" ]; do pause "the server gave no counters"; done
    grep '^STATS ' "$work/server" | tail -n 1 > "$work/stats"
}

counter() { sed -n "s/.*\"$1\":\([0-9]*\).*/\1/p" "$work/stats"; }

until_streams() { # COUNT
    waited=0
    ask
    while [ "$(counter streams)" -lt "$1" ]; do
        kill -0 "$driver" 2> /dev/null || break
        sleep 0.05
        waited=$((waited + 1))
        [ "$waited" -le 1200 ] || fail "the server saw $(counter streams) of $1 streams"
        ask
    done
}

passed=0
failed=0
verdict() { # NAME VALUE TEST...
    name=$1
    value=$2
    shift 2
    if "$@"; then
        echo "PASS $name ($value)"
        passed=$((passed + 1))
    else
        echo "FAIL $name ($value)"
        failed=$((failed + 1))
    fi
}

target() { # PORT: the usual target, which a case changes
    port=$1
    ca=$pki/ca.pem
    cert=$pki/client.pem
    key=$pki/client.key
    pins=$pki/pin-both.bin
    name_=localhost
    workers=1
    queue=4
}

drive() { # COMMANDS ANSWERS: run the driver, leave its process in `driver`
    "$client" 127.0.0.1 "$port" "$name_" "localhost:$port" "$ca" "$cert" "$key" "$pins" "$workers" "$queue" \
        < "$1" > "$2" 2>> "$work/errors" &
    driver=$!
}

settle() { # Wait for the driver. Its exit status goes to `ended`.
    ended=0
    wait "$driver" || ended=$?
    driver=
}

judge() { # LIST [CALLS]: check the answers
    status=0
    "$cases" check "$1" "$main" "$work/$1.answers" ${2+"$2"} > "$work/verdicts" || status=$?
    cat "$work/verdicts"
    good=$(grep -c '^PASS ' "$work/verdicts" || :)
    bad=$(grep -c '^FAIL ' "$work/verdicts" || :)
    passed=$((passed + good))
    failed=$((failed + bad))
    if [ "$status" -ne 0 ] && [ "$bad" -eq 0 ]; then fail "the check of $1 ended with status $status"; fi
}

play() { # LIST: all commands at once
    "$cases" commands "$1" "$main" | sed '/^S /d' > "$work/$1.commands"
    drive "$work/$1.commands" "$work/$1.answers"
    settle
    judge "$1"
}

# The driver of the first list gets its commands in parts. The server's counters
# tell when it has made the calls of a part.
"$cases" commands calls "$main" > "$work/calls.list"
mkfifo "$work/calls.commands"
target "$main"
drive "$work/calls.commands" "$work/calls.answers"
exec 3> "$work/calls.commands"
marks=0
while read -r line; do
    case $line in
    'S '*)
        until_streams "${line#S }"
        marks=$((marks + 1))
        case $marks in
        1) before=$(counter client_cancels) ;;
        2)
            sleep 0.2
            ask
            cancels=$(($(counter client_cancels) - before))
            ;;
        3) sessions=$(counter sessions) ;;
        esac
        ;;
    *) echo "$line" >&3 ;;
    esac
done < "$work/calls.list"
exec 3>&-
[ "$marks" -eq 3 ] || fail "the list of calls has $marks marks"
settle
judge calls
verdict "stalled streams cancelled (RST_STREAM 8)" "$cancels" [ "$cancels" -ge 2 ]
ask
opened=$(($(counter sessions) - sessions))
verdict "one new connection per reconnect" "$opened" [ "$opened" -eq 5 ]
verdict "server saw no bad request" "$(counter bad)" [ "$(counter bad)" -eq 0 ]
verdict "driver exits cleanly" "$ended" [ "$ended" -eq 0 ]

# Each of these drivers makes one call.
target "$("$cases" port)"; play closed-port
target "$main"; ca=$pki/other-ca.pem; play wrong-ca
target "$main"; name_=wrong.test; play wrong-name
target "$main"; name_=127.0.0.1; play ip-name
target "$main"; pins=$pki/pin-wrong.bin; play wrong-pin
target "$main"; pins=-; play no-pins
target "$main"; ca=-; play empty-trust
target "$main"; key=-; play lone-certificate
target "$main"; cert=-; key=-; play no-client-certificate
target "$alpn"; play alpn
target "$stall"; play stall-deadline
target "$stall"; play stall-connect

target "$main"; queue=0; play full
target "$main"; queue=8; play queued
target "$main"; workers=4; queue=64; play many

# What the driver holds in KiB: resident, compressed and swapped pages. The
# resident size alone falls and rises when a busy machine pages the driver out.
held() {
    if [ -r "/proc/$driver/status" ]; then
        awk '/^(RssAnon|VmSwap):/ { kib += $2 } END { print kib + 0 }' "/proc/$driver/status"
    else
        /usr/bin/footprint -f bytes "$driver" | awk '/Footprint:/ {
            for (i = 1; i < NF; i++) if ($i == "Footprint:") { print int($(i + 1) / 1024); exit }
        }'
    fi
}

files() {
    lsof -n -P -p "$driver" 2> /dev/null | awk 'NR > 1 && $4 ~ /^[0-9]/ { n++ } END { print n + 0 }'
}

sample() { # CALLS: add a line to $work/samples
    memory=$(held)
    open=$(files)
    [ -n "$memory" ] || fail "cannot read the memory of the driver"
    echo "$1 $memory $open" >> "$work/samples"
    echo "  $1 calls: $memory KiB, $open open files, $(counter live_sessions) connections, $(counter open_streams) open streams"
}

# Take a sample at every STEP streams until the server has seen TOTAL streams, or
# until it has seen no new one for two seconds.
watch() { # TOTAL STEP
    base=$(counter streams)
    due=$2
    last=0
    still=0
    while [ "$last" -lt "$1" ] && [ "$still" -lt 40 ]; do
        kill -0 "$driver" 2> /dev/null || fail "the driver stopped"
        sleep 0.05
        ask
        now=$(($(counter streams) - base))
        if [ "$now" -eq "$last" ]; then still=$((still + 1)); else still=0; fi
        last=$now
        if [ "$now" -ge "$due" ]; then
            sample "$now"
            while [ "$due" -le "$now" ]; do due=$((due + $2)); done
        fi
    done
}

if [ "$leak" -gt 0 ]; then
    "$cases" commands long "$main" "$leak" > "$work/long.list"
    mkfifo "$work/long.commands"
    target "$main"
    workers=8
    queue=64
    drive "$work/long.commands" "$work/long.answers"
    exec 3> "$work/long.commands"
    sleep 1
    echo "  before: $(held) KiB, $(files) open files"
    ask
    sessions=$(counter sessions)
    : > "$work/samples"
    sed -n 1p "$work/long.list" >&3
    watch "$leak" $((leak / 20))
    opened=$(($(counter sessions) - sessions))
    verdict "no reconnects during the run" "$opened" [ "$opened" -le 8 ]
    # The first fifth of the calls warms the driver up.
    flat=$(awk -v from=$((leak / 5)) '$1 >= from {
            if (!n++) { first = $2; files = $3 }
            if ($2 > top) top = $2
            if ($3 > most) most = $3
        } END {
            if (!n) { print "no samples no 0 0 0 0"; exit }
            room = first / 10 > 4096 ? first / 10 : 4096
            print (top - first <= room ? "flat" : "grew"), (most - files <= 2 ? "flat" : "grew"), first, top, files, most
        }' "$work/samples")
    # shellcheck disable=SC2086
    set -- $flat
    verdict "footprint flat after warm-up" "$3 to $4 KiB" [ "$1" = flat ]
    verdict "descriptors flat" "$5 to $6" [ "$2" = flat ]
    warm=$5
    sessions=$(counter sessions)
    churn=$(sed -n 2p "$work/long.list" | cut -d ' ' -f 3)
    sed -n 2p "$work/long.list" >&3
    watch "$churn" $((churn / 10))
    echo "  churn: $(($(counter sessions) - sessions)) new connections"
    sleep 1
    open=$(files)
    ask
    echo "  after churn: $(held) KiB, $open open files, $(counter live_sessions) connections"
    verdict "descriptors after churn" "$open, warm $warm" [ "$open" -le $((warm + 2)) ]
    sed -n '3,$p' "$work/long.list" >&3
    exec 3>&-
    settle
    judge long "$leak"
    verdict "leak driver exits cleanly" "$ended" [ "$ended" -eq 0 ]
fi

ask
cat "$work/stats"
echo quit >&4
exec 4>&-
status=0
wait "$server" || status=$?
server=
[ "$status" -eq 0 ] || fail "the server ended with status $status"
want=112
[ "$leak" -eq 0 ] || want=120
echo "$passed passed, $failed failed"
if [ "$passed" -ne "$want" ] || [ "$failed" -ne 0 ]; then
    echo "$0: $want cases must pass" >&2
    exit 1
fi
