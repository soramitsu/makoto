#!/bin/sh
# Internal process adapter. The caller authenticates its sources before
# preparing a private directory and a dependency plan with kernel_bundle.
# Each wave depends only on modules in earlier waves.
set -eu
tools=$1 jobs=$2 stack=$3
export LEAN_PATH="$PWD" PATH="$tools:$PATH"
check_wave() {
    xargs -n 1 -P "$jobs" sh -c '
        name=$3
        if ! ("$1/lean" -j1 "-s$2" -o "$name.olean" "$name.lean" &&
               "$1/leanchecker" "$name") >"$name.log" 2>&1; then
            echo "kernel replay failed for $name" >&2
            tail -c 2000 "$name.log" >&2
            exit 1
        fi
        printf "%s\n" "$name"
    ' sh "$tools" "$stack" <wave
}
current=''
while read -r level name; do
    case "$name" in ''|*[!a-zA-Z0-9_]*) exit 1 ;; esac
    if [ "$level" != "$current" ]; then
        if [ -n "$current" ]; then check_wave; fi
        current=$level
        : >wave
    fi
    printf '%s\n' "$name" >>wave
done <plan
test -n "$current"
check_wave
