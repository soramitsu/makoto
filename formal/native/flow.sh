#!/bin/sh
# Generate candidate stack tables, then check every batch in Lean.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: flow.sh --image IMAGE --output FILE [--build DIR | --call-rank emit|branches|mutations]'
}
bad() { usage >&2; exit 2; }
image='' output='' keep='' mode=lift
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image) [ "$#" -ge 2 ] || bad; shift; image=$1 ;;
        --output) [ "$#" -ge 2 ] || bad; shift; output=$1 ;;
        --build) [ "$#" -ge 2 ] || bad; shift; keep=$1 ;;
        --call-rank) [ "$#" -ge 2 ] || bad; shift; mode=$1
            case "$mode" in emit|branches|mutations) ;; *) bad;; esac ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$output" ] || bad
[ "$mode" = lift ] || [ -z "$keep" ] || bad
tmp=$(mktemp -d "${TMPDIR:-/tmp}/flow.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
cp -- "$image" "$tmp/program"
build() {
    mkdir "$tmp/$1"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
flow=${MAKOTO_LINKED_FLOW:-$(build linked_flow)}
"$reader" index "$tmp/program" > "$tmp/index"
"$reader" linkage "$tmp/program" > "$tmp/linkage"
if [ "$mode" != lift ]; then
    "$flow" "$mode" "$tmp/index" "$tmp/linkage" "$tmp/program" > "$tmp/view"
    cat "$tmp/view" > "$output"
    exit 0
fi
mkdir "$tmp/build"
"$flow" lift "$tmp/index" "$tmp/linkage" "$tmp/program" "$tmp/build" > "$tmp/packet"
head -n 1 "$tmp/packet" > "$tmp/plan"
jq -er '.jobs[] | @tsv' "$tmp/plan" > "$tmp/jobs"
(
    cd "$here/../lean"
    export LEAN_PATH="$tmp/build"
    lean -DwarningAsError=true -R "$here" -o "$LEAN_PATH/Flow.olean" "$here/Flow.lean"
    # Modules share the same immutable Flow and have no cross-imports.
    xargs -P "${FLOW_WORKERS:-4}" -n 2 sh -ec '
        lean -j1 -M4096 -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/$1.olean" "$LEAN_PATH/$1.lean"
        leanchecker "$1"
        echo "Replayed $2 linked instructions in $1"
    ' flow < "$tmp/jobs"
)
if [ -n "$keep" ]; then
    mkdir -p -- "$keep"
    cp "$tmp/build/"*.lean "$tmp/build/"*.olean "$keep/"
fi
tail -n +2 "$tmp/packet" > "$output"
jq -er '"\(.routines) routines checked, \(.words) reachable instructions"' "$tmp/plan"
