#!/bin/sh
# Replay the independent callee checks twice, using the original image
# first. The edit must be the only reason that a supported check fails.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() { echo "usage: span_calls.sh --mutations ARTIFACT CORE"; }
bad() { usage >&2; exit 2; }
image='' core='' requested=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --mutations) requested=yes ;;
        -*) bad ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           else bad
           fi ;;
    esac
    shift
done
test -n "$requested" && test -n "$image" && test -n "$core" || bad
tmp=$(mktemp -d "${TMPDIR:-/tmp}/span-calls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
cp "$image" "$tmp/program"
cp "$core" "$tmp/core"
for package in image image_controls checked_buffers checked_calls encoder_calls tagged_read; do
    mkdir "$tmp/$package"
    cp -R "$here/$package/Kamotsu.toml" "$here/$package/src" "$tmp/$package/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$package" build >&2
done
cd "$tmp"
image=./image/target/debug/image
buffers=./checked_buffers/target/debug/checked_buffers
"$image" ranges program core > ranges
"$image" linkage program > linkage
"$buffers" metadata core ranges > metadata
prepare() {
    "$buffers" prepare case "$1" "$2" linkage > request
    sed -n '1,2p' request > dispatch
    sed '1,2d' request > packet
}
check() {
    case "$1" in
        encoder) ./encoder_calls/target/debug/encoder_calls packet ;;
        tagged) ./tagged_read/target/debug/tagged_read control packet ;;
        control|put-span) ./checked_calls/target/debug/checked_calls "$1" packet ;;
        begin|reserve|patch|write_paths|read_paths) "$buffers" "$1" packet ;;
        *) echo "unknown caller checker" >&2; return 2 ;;
    esac
}
i=0
while [ "$i" -lt 50 ]; do
    ./image_controls/target/debug/image_controls callers metadata program "$i" > response
    head -n 1 response > case
    tail -n +2 response > candidate
    prepare ranges program
    cp dispatch old-dispatch
    cp packet original
    command=$(sed -n '1p' dispatch)
    if ! check "$command" > /dev/null; then
        echo "unsupported original caller at case $i" >&2
        exit 1
    fi
    "$image" ranges candidate core > changed
    prepare changed candidate
    cmp old-dispatch dispatch
    if cmp -s original packet; then
        echo "unchanged caller at case $i" >&2
        exit 1
    fi
    if check "$command" > result 2> error; then
        echo "accepted changed caller at case $i" >&2
        exit 1
    else
        status=$?
        if [ "$status" -ne 1 ] || [ -s result ] || [ ! -s error ]; then
            cat error >&2
            exit 1
        fi
    fi
    sed -n '2p' dispatch
    i=$((i+1))
done
echo "$i mutations rejected."
