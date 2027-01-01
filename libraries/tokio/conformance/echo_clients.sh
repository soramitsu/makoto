#!/bin/sh
# Waves of 64 concurrent clients against the echo server of tokio.
#
# usage: echo_clients.sh ECHO PEER [WAVES]
#
# ECHO and PEER are the programs built from echo/ and peer/.
set -eu
if [ "$#" -ne 2 ] && [ "$#" -ne 3 ]; then
    echo "usage: $0 ECHO PEER [WAVES]" >&2
    exit 2
fi
echo=$1
peer=$2
waves=${3-3}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-echo.XXXXXXXX")
server=
trap '[ -z "$server" ] || kill "$server" 2>/dev/null || :; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# macOS can leave the TCP sockets out of netstat's list, depending on the program
# that started this script. lsof finds them then.
listens() {
    netstat -an | grep -Eq "127\.0\.0\.1[.:]$port .*LISTEN" ||
        lsof -nP -iTCP:"$port" -sTCP:LISTEN > /dev/null 2>&1
}

port=$("$peer" port)
"$echo" "$((waves * 64))" "$port" > "$work/server" 2>&1 &
server=$!
looks=0
until listens; do
    looks=$((looks + 1))
    if [ "$looks" -gt 600 ] || ! kill -0 "$server" 2>/dev/null; then
        cat "$work/server" >&2
        echo "$0: the server did not start" >&2
        exit 1
    fi
    sleep 0.1
done
clients=0
"$peer" echo "$port" "$waves" > "$work/clients" || clients=$?
# After a failure the server may wait a minute for the missing clients.
if [ "$clients" -ne 0 ]; then kill "$server"; fi
status=0
wait "$server" || status=$?
server=
cat "$work/clients"
sent=$(sed -n 's/^clients sent \([0-9]*\) bytes$/\1/p' "$work/clients")
identical=$(grep -c ' 64 identical echoes$' "$work/clients" || :)
sed 's/^/server: /' "$work/server"
if [ "$((clients + status))" -eq 0 ] && [ "$waves" -gt 0 ] && [ "$identical" -eq "$waves" ] &&
    grep -qx "served $((waves * 64)) bytes $sent failures 0" "$work/server"; then
    echo PASS
else
    echo "FAIL: exit status $clients of the clients and $status of the server"
    exit 1
fi
