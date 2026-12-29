#!/bin/sh
# Reconstruct the writer handoffs from the linked instructions, then
# replay their argument-domain proofs independently in Lean.
set -eu
usage() { echo 'usage: forward_domains.sh --image FILE --core FILE (--out DIR [--replay FILE] | --observe)'; }
bad() { usage >&2; exit 2; }
image='' core='' destination='' previous='' observe=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --observe) observe=yes ;;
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
[ -n "$image" ] && [ -n "$core" ] || bad
if [ "$observe" = yes ]; then
    [ -z "$destination$previous" ] || bad
else
    [ -n "$destination" ] || bad
fi
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/writer-loans.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
buffers=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
object=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
loans=${MAKOTO_WRITER_DOMAINS:-$(literal_build release/writer_domains)}
cp "$image" "$work/image"
cp "$core" "$work/core"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
"$tables" select "$work/core" "$native/checked_calls/span.json" > "$work/span"
"$calls" bind "$work/span" >/dev/null
for group in array fields; do
    "$tables" select "$work/core" "$native/checked_buffers/$group.json" > "$work/buffers"
    "$buffers" "bind-$group" "$work/buffers" >/dev/null
done
"$tables" select "$work/core" "$native/text_object/core.json" > "$work/text"
"$object" bind "$work/text" > "$work/size"

"$loans" requests "$work/image" "$work/core" "$work/ranges" > "$work/plan"
jq -ec '.tasks[]' "$work/plan" > "$work/jobs"
: > "$work/traces"
while read -r task; do
    printf '%s' "$task" > "$work/request"
    "$calls" loans "$work/request" >> "$work/traces"
    echo >> "$work/traces"
done < "$work/jobs"
jq -cjs . "$work/traces" > "$work/observations"
"$loans" linked "$work/plan" "$work/observations" "$work/size" \
    "$release/forward_domains.lean.inc" > "$work/packet"
if [ "$observe" = yes ]; then
    cat "$work/packet"
    exit 0
fi
stage=$work/proof
mkdir "$stage"
jq -ej '.[1]' "$work/packet" > "$stage/ForwardDomains.lean"
literal_lean "$stage" ForwardDomains plain
set --
if [ -n "$previous" ]; then set -- "$previous"; fi
"$loans" archive "$work/image" "$work/core" "$work/packet" "$@" > "$work/domains.json" || {
    echo 'stale writer argument-domain evidence' >&2
    exit 1
}
mkdir -p "$destination"
cp "$stage/ForwardDomains.lean" "$stage/ForwardDomains.olean" "$destination/"
mv "$work/domains.json" "$destination/domains.json"
printf 'Verified writer call domains: %s\n' "$(jq '.[0]|length' "$work/packet")"
