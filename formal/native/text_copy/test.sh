#!/bin/sh
# Compare the original independently observed copy paths and Lean sources.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/text_copy
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
ref=$here/../release/copy_paths/fixture
cd "$tmp"
reject() {
    if "$bin" "$@" > invalid 2> error; then
        echo "accepted $*" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s invalid
    grep -qx 'invalid slice copy path' error
}
for mode in payload text; do
    jq -c --arg key "$mode" '.[$key]|{payload:($key=="payload"),pc,imports:[[.memcpy,"_memcpy"]]}' \
        "$ref/observations.json" > metadata
    xxd -r -p "$ref/$mode.hex" > body
    "$bin" zero metadata body > empty
    "$bin" positive metadata body > nonempty
    jq -c -s 'map([.[0],(.[1]|length),.[2],.[3],.[4]])' empty nonempty > paths
    jq -c --arg key "$mode" '.[$key].rows' "$ref/observations.json" > expected
    cmp expected paths
    "$bin" source metadata body > CopyCandidate.lean
    cmp "$ref/$mode.lean.inc" CopyCandidate.lean
    jq '.imports[0][0]+=4' metadata > stale
    reject positive stale body
    jq '.imports[0][1]="_memmove"' metadata > stale
    reject source stale body
    grep -q 'unexpected call' error
    sed '1s/.*/000000b4/' "$ref/$mode.hex" | xxd -r -p > cycle
    reject zero metadata cycle
    sed '1s/.*/c0035fd6/' "$ref/$mode.hex" | xxd -r -p > early
    reject positive metadata early
    reject source metadata body extra
    if [ "${COPY_CHECK_LEAN:-0}" = 1 ]; then
        (
            cd "$here/../../lean"
            export LEAN_PATH="$tmp:$PWD/.lake/build/lib/lean"
            lean -DwarningAsError=true -R "$here/.." -o "$tmp/TextCopy.olean" "$here/../TextCopy.lean"
            lean -DwarningAsError=true -R "$tmp" -o "$tmp/CopyCandidate.olean" "$tmp/CopyCandidate.lean"
            leanchecker CopyCandidate
        )
    fi
done
echo 'Matched four copy paths and two Lean modules. Rejected ten invalid requests.'
