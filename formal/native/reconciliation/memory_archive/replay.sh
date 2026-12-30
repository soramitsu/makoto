#!/bin/sh
# Replay memory or branch modules in native schedule order. Only use this
# incremental path with a prior replay and objects the caller already trusts.
set -eu
dest=$1 lean=$2
cd "$dest"
# The branch worker links only the selected objects into dest. The
# memory worker supplies an already trusted dependency directory.
export LEAN_PATH="$dest${3:+:$3}" PATH="$lean:$PATH"
while IFS= read -r name; do
    echo "Checking $name"
    if ! ( "$lean/lean" -j1 -s262144 -o "$name.olean" "$name.lean" &&
           "$lean/leanchecker" "$name" ) >"$name.log" 2>&1; then
        echo "kernel check failed: $name" >&2
        tail -c 1600 "$name.log" >&2
        exit 1
    fi
done
