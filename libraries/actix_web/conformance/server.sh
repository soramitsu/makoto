# shellcheck shell=sh disable=SC2034,SC2154
# Start and stop the demo server. The scripts of this directory read this file.
#
# It needs `demo`, `peer` and `work`, and sets `server` to the process of the
# running server and `port` to its port.

server=

start_server() { # MODE
    port=$("$peer" port)
    "$demo" "$1" "$port" 1024 > "$work/server.$1" 2>&1 &
    server=$!
    tries=0
    while "$peer" silent "$port"; do
        tries=$((tries + 1))
        if [ "$tries" -gt 300 ] || ! kill -0 "$server" 2> /dev/null; then
            echo "$0: the demo server did not start" >&2
            cat "$work/server.$1" >&2
            exit 1
        fi
        sleep 0.1
    done
}

# Wait up to 40 seconds for the server to exit. Its status goes to `ended`.
await_server() {
    tries=0
    while kill -0 "$server" 2> /dev/null; do
        tries=$((tries + 1))
        if [ "$tries" -gt 400 ]; then
            kill -9 "$server"
            break
        fi
        sleep 0.1
    done
    ended=0
    wait "$server" || ended=$?
    server=
}

stop_server() {
    "$peer" stop "$port" || :
    await_server
}

drop_server() {
    if [ -n "$server" ]; then kill "$server" 2> /dev/null || :; fi
}
