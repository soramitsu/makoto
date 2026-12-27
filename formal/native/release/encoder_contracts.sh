#!/bin/sh
# Verify the complete encoder and account for every verified frame path.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 STAGE OUTPUT [--replay-frame PATH] [--kamotsu PATH] [--image FILE] [--core FILE]"
    exit "$1"
}
case ${1:-} in -h|--help) usage 0 ;; esac
[ "$#" -ge 2 ] || usage 2 >&2
mkdir -p "$1"
stage=$(CDPATH='' cd "$1" && pwd -P)
output=$2
shift 2
image=$stage/string-benchmark
core=$stage/library.core.json
kamotsu=${KAMOTSU:-kamotsu}
replay=
while [ "$#" -gt 0 ]; do
    [ -n "${2:-}" ] || usage 2 >&2
    case $1 in
        --replay-frame) replay=$2 ;;
        --kamotsu) kamotsu=$2 ;;
        --image) image=$2 ;;
        --core) core=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
. "$here/encoder/drive.sh"
engine preflight "$tmp/preflight" "$tmp/library" "$stage/preflight"
engine crc64 "$tmp/checksum"
engine progress "$tmp/progress" "$stage/crc-progress"
set --
if [ -n "$replay" ]; then set -- "$replay"; fi
engine frame "$tmp/frame" "$stage/frame" "$tmp/traces" "$@"
publish contracts "$tmp/image" "$tmp/library" "$tmp/preflight" "$tmp/checksum" \
    "$tmp/progress" "$tmp/frame" "$tmp/traces"
