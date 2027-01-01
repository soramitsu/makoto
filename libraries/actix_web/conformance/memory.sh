#!/bin/sh
# Show the memory zones of the demo server between phases of the soak mix.
#
# usage: memory.sh DEMO PEER [TOTAL...]
#
# This needs vmmap and runs on macOS only. PEER sends each TOTAL (100000 400000
# 500000) on 16 connections, which it opens again for each TOTAL because vmmap
# can take longer than the server keeps an idle connection. A constant number
# of live allocations with a growing resident size means fragmentation and not
# a leak.
set -eu
usage() {
    echo "usage: $0 DEMO PEER [TOTAL...]" >&2
    exit 2
}
[ "$#" -ge 2 ] || usage
demo=$1
peer=$2
shift 2
[ "$#" -gt 0 ] || set -- 100000 400000 500000
for program in "$demo" "$peer" /usr/bin/vmmap; do
    if [ ! -x "$program" ]; then
        echo "$0: $program is not a program" >&2
        exit 1
    fi
done
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/actix-memory.XXXXXXXX")
# shellcheck source=server.sh
. "$here/server.sh"
client=
finish() {
    if [ -n "$client" ]; then kill "$client" 2> /dev/null || :; fi
    drop_server
    rm -rf "$work"
}
trap finish EXIT
trap 'exit 1' HUP INT TERM

show() { # LABEL
    echo "== $1, resident $(ps -o rss= -p "$server") KiB"
    /usr/bin/vmmap -summary "$server" 2> /dev/null |
        grep -E '^(Physical footprint|MALLOC_|Stack|VM_ALLOCATE|TOTAL|DefaultMallocZone)' || :
}

start_server c
"$peer" phases "$port" "$work/phase" "$@" > "$work/answers" &
client=$!
sent=0
phase=0
for size in 0 "$@"; do
    while [ ! -e "$work/phase.$phase" ]; do
        if ! kill -0 "$client" 2> /dev/null; then
            echo "$0: the peer stopped in phase $phase" >&2
            exit 1
        fi
        sleep 0.1
    done
    sent=$((sent + size))
    show "after $sent requests"
    echo go > "$work/phase.$phase.go"
    phase=$((phase + 1))
done
status=0
wait "$client" || status=$?
client=
sleep 1
show "connections closed"
stop_server
if [ "$status" -ne 0 ] || [ "$ended" -ne 0 ]; then
    echo "$0: the peer exited with $status and the server with $ended" >&2
    exit 1
fi
