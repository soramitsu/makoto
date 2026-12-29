#!/bin/sh
# Check the linked affine execution and the independent Lean termination
# theorem before publishing a report. Replay also checks the old source.
set -eu
usage() { echo 'usage: crc16_progress.sh --image IMAGE --core CORE --out DIR [--replay FILE]'; }
bad() { usage >&2; exit 2; }
image='' core='' destination='' previous=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image|--core|--out|--replay)
            [ "$#" -ge 2 ] || bad
            case "$1" in
                --image) image=$2 ;;
                --core) core=$2 ;;
                --out) destination=$2 ;;
                --replay) previous=$2 ;;
            esac
            shift ;;
        --image=*) image=${1#*=} ;;
        --core=*) core=${1#*=} ;;
        --out=*) destination=${1#*=} ;;
        --replay=*) previous=${1#*=} ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$destination" ] || bad
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/crc16-progress.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
ccitt_prepare "$image" "$core"
binding=${MAKOTO_CRC_BINDINGS:-$(literal_build release/crc_bindings)}
"$machine" release "$work/selection" "$work/table" > "$work/counts"
cat "$release/crc16_progress.lean.inc" "$release/crc_bindings/prefix.lean.inc" > "$work/template"
"$binding" prefix-linked "$work/selection" "$work/counts" "$work/template" > "$work/packet"
head -n 1 "$work/packet" > "$work/record"
stage=$work/proof
mkdir "$stage"
sed '1d' "$work/packet" > "$stage/Crc16Progress.lean"
set --
if [ -n "$previous" ]; then
    set -- "$previous" "$(dirname "$previous")/Crc16Progress.lean"
fi
(
    cd "$formal"
    export LEAN_PATH="$stage"
    lean -j1 -DwarningAsError=true -R "$stage" -o "$stage/Crc16Progress.olean" "$stage/Crc16Progress.lean"
    leanchecker Crc16Progress
)
"$binding" prefix-report "$work/record" "$stage/Crc16Progress.lean" "$work/image" "$work/core" "$@" \
    > "$stage/progress.json" || { echo 'stale CRC16 progress evidence' >&2; exit 1; }
mkdir -p "$destination"
cp "$stage/Crc16Progress.lean" "$stage/Crc16Progress.olean" "$destination/"
mv "$stage/progress.json" "$destination/progress.json"
echo "Proved CRC16 returns: ['literal::prefix_crc', 'literal::checksum']"
