#!/bin/sh
# Usage: sh test.sh [path/to/operand_atoms]
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/operand_atoms
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    actual=$(shasum -a 256 "$1" | cut -d' ' -f1)
    [ "$actual" = "$2" ] || { echo "unexpected $1 SHA256 $actual" >&2; exit 1; }
}
reject() {
    if "$bin" "$@" >"$work/result" 2>"$work/error"; then
        echo "accepted changed input for $1" >&2
        exit 1
    else
        status=$?
        [ "$status" = 1 ] && [ ! -s "$work/result" ] || exit 1
    fi
}

obs=$here/observations.json
"$bin" classify "$obs" >"$work/atoms"
echo >>"$work/atoms"
digest "$work/atoms" ac20d62d6d53899a59c87b1896a7f1624394e9fb2a4b33dffefe4c0f4d0b3642
jq -c '[.[7],.[8],.[15],.[17]]' "$obs" >"$work/reads"
"$bin" path "$work/reads" >"$work/paths"
echo >>"$work/paths"
digest "$work/paths" 6276b30e728b5390158522059de659bb86852e2d4a323726f8e349519615f2a2

# Change one source or target observation per run.
while IFS= read -r edit; do
    sed "$edit" "$obs" >"$work/changed"
    reject classify "$work/changed"
done <<'EDITS'
2s/,"zpattern",/,"zchanged",/
3s/,"false",""/,"true",""/
4s/else {/elif {/
5s/,"zCmp_EQ",""/,"zCmp_NE",""/
6s/zM ==/zM !=/
7s/INT64_C(1)/INT64_C(2)/
8s/INT64_C(128)/INT64_C(129)/
9s/zimm9h"\],\["id","zimm9l/zimm9l"],["id","zimm9h/
10s/UINT64_C(5)/UINT64_C(4)/
11s/INT64_C(32)/INT64_C(64)/
12s/zsizze !=/zsizze ==/
14s/"zrot"\],1/"zrot"],0/
15s/"zrot"\],0/"zrot"],1/
16s/INT64_C(8)/INT64_C(16)/
17s/sail_signed/sail_unsigned/
17s/\[79,"="/[99,"="/
17s/\[75,"lbits"/[99,"lbits"/
19s/,"zZd, /,"zX, /
EDITS
echo '18 operand forms, four conversion paths and 18 rejected edits'

gzip -dc "$here/groups.json.gz" >"$work/groups"
"$bin" inventory "$work/groups" >"$work/inventory"
jq -cS '.[0]' "$work/inventory" >"$work/summary"
jq -cS '.[1]' "$work/inventory" >"$work/positions"
digest "$work/summary" 53f28e80aa074a86456f28075414224f2cf77abd8dcb4b64471016dc5170baab
digest "$work/positions" 47f87e0ae39ae99584e244eabf5913ffad3fd87567a70b673231ab4b4580f500
jq -c '.[1].rows' "$work/inventory" >"$work/rows"
template=$here/ExecutionRows.lean.in
"$bin" rows "$work/rows" "$template" >"$work/ExecutionRows.lean"
digest "$work/ExecutionRows.lean" 1e5b6fff43cc7da91e5949e994f8a5cd09a79ddf819650428124c336182ed10a
jq -c '.[0:2]' "$work/groups" >"$work/short"
reject inventory "$work/short"
jq -c '.[1][0]=.[0][0]' "$work/short" >"$work/repeated"
reject sample "$work/repeated"
jq -c '.[1][1][0]=[]' "$work/short" >"$work/missing"
reject sample "$work/missing"
jq -c '.[0][0][0]="unknown"' "$work/rows" >"$work/unknown"
reject rows "$work/unknown" "$template"
reject rows "$work/rows" "$work/rows"
echo '11,235 calls, 74,449 slots, 4,651 shapes and Lean bytes agree'

reject runtime "$obs" "$obs" "$obs"
if [ -n "${OPERAND_RUNTIME:-}" ]; then
    lib=$OPERAND_RUNTIME
    "$bin" runtime "$lib/sail.c" "$lib/sail.h" "$lib/prelude.sail" >"$work/helpers"
    echo >>"$work/helpers"
    digest "$work/helpers" fb6232daebafe720091de49147562118fffe515eb6b5ceb16832ac2dc2801efe
    mkdir "$work/edited"
    for name in sail.c sail.h prelude.sail; do
        cp "$lib/sail.c" "$lib/sail.h" "$lib/prelude.sail" "$work/edited/"
        echo >>"$work/edited/$name"
        reject runtime "$work/edited/sail.c" "$work/edited/sail.h" "$work/edited/prelude.sail"
    done
    echo 'nine C definitions, two Sail externals and three runtime mutations'
fi
if [ -n "${OPERAND_LEAN_BIN:-}" ]; then
    cp "$here/../ExecutionOperands.lean" "$work/"
    export PATH="$OPERAND_LEAN_BIN:$PATH" LEAN_PATH=$work LEAN_NUM_THREADS=1
    (
        cd "$work"
        lean --version | grep '^Lean (version 4\.30\.0,'
        for name in ExecutionOperands ExecutionRows; do
            lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean" >"$name.log" 2>&1
            leanchecker "$name"
        done
        digest ExecutionOperands.log 2cad7e2b196942fdf354c85658d09a150e859437eda4dedc645d4b7765d47c8d
        digest ExecutionRows.log fa87799ad49e1469853eb3afa1817d90b7486c5cc6eb81fac623d67f3ec049ff
    )
fi
