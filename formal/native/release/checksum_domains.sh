#!/bin/sh
# Regenerate all public CRC call obligations and trace both closed callers.
# Retained SAT proofs are candidates only for byte-identical problems.
set -eu
usage() { echo 'usage: checksum_domains.sh --image IMAGE --core CORE --out DIR [--replay DIR | --refutations DIR | --helper FILE]'; }
bad() { usage >&2; exit 2; }
image='' core='' destination='' previous='' refutations='' helper=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image|--core|--out|--replay|--refutations|--helper)
            [ "$#" -ge 2 ] || bad
            case "$1" in
                --image) image=$2 ;;
                --core) core=$2 ;;
                --out) destination=$2 ;;
                --replay) previous=$2 ;;
                --refutations) refutations=$2 ;;
                --helper) helper=$2 ;;
            esac
            shift ;;
        --image=*) image=${1#*=} ;;
        --core=*) core=${1#*=} ;;
        --out=*) destination=${1#*=} ;;
        --replay=*) previous=${1#*=} ;;
        --refutations=*) refutations=${1#*=} ;;
        --helper=*) helper=${1#*=} ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$destination" ] || bad
[ -z "$previous" ] || [ -z "$refutations" ] || bad
archive=${previous:-$refutations}
[ -z "$helper" ] || [ -z "$archive" ] || bad
if [ -n "$archive" ]; then archive=$(CDPATH='' cd -- "$archive" && pwd -P); fi
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/checksum-domains.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
cp "$image" "$work/image"
cp "$core" "$work/core"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
echo '["_mk_crc64_xz_copy"]' > "$work/keys"
"$reader" code "$work/image" "$work/keys" > "$work/body"
stage=$work/proof
mkdir "$stage"
cp "$release/CrcSpan.lean" "$stage/"
literal_lean "$stage" CrcSpan plain
if [ -n "$helper" ]; then
    binding=${MAKOTO_CRC_BINDINGS:-$(literal_build release/crc_bindings)}
    "$tables" select "$work/core" "$native/crc64_machine/wrapper.json" \
        "$work/ranges" "$work/image" > "$work/selection"
    "$binding" linked-span "$work/selection" "$work/core" "$work/body" "$helper" \
        "$release/crc_bindings/span.lean.inc" "$work/image" > "$work/packet"
    sed '1d' "$work/packet" > "$stage/Candidate.lean"
    literal_lean "$stage" Candidate plain
    mkdir "$destination"
    cp -R "$stage/." "$destination/"
    head -n 1 "$work/packet"
    exit 0
fi
closed=${MAKOTO_FRAME_CLOSED:-$(literal_build frame_closed)}
trace=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
loans=${MAKOTO_CRC_LOANS:-$(literal_build release/crc_loans)}
"$reader" index "$work/image" > "$work/index"
"$loans" layout "$work/index" "$work/ranges" "$work/body" > "$work/layout"
"$loans" inventory "$work/image" "$work/layout" "$work/core" > "$work/sites"
"$closed" observe "$work/image" "$work/core" "$work/index" "$work/ranges" "$work/body" > "$work/fixtures"
plan=reader
if jq -e 'any(.fns[]; .name.module=="frame" and .name.name=="inspect_header_bounded")' "$work/core" >/dev/null; then
    plan=stream
fi
for name in seal_frame write_frame open_frame; do
    folder=$stage/$name
    mkdir "$folder"
    selection=writer
    case "$name" in
        write_frame) literal_audit "$folder" SliceDistance ;;
        open_frame) literal_audit "$folder" FramePadding; selection=$plan ;;
    esac
    "$tables" select "$work/core" "$native/frame_trace/$selection.json" \
        "$work/ranges" "$work/image" > "$work/selection"
    "$trace" "$name" "$work/selection" "$work/body" crc-sites > "$work/$name"
    jq -ej '.[0]' "$work/$name" > "$work/goal"
    "$loans" "$name" "$work/goal" "$native/core_axioms.lean.inc" > "$folder/CrcLoan.lean"
    literal_lean "$folder" CrcLoan "${archive:+$archive/$name}"
done
"$loans" linked "$work/image" "$work/layout" "$work/core" "$work" \
    "$release/checksum_domains.lean.inc" "$native/core_axioms.lean.inc" > "$work/packet"
head -n 1 "$work/packet" > "$work/record"
sed '1d' "$work/packet" > "$stage/ChecksumDomains.lean"
literal_lean "$stage" ChecksumDomains plain
set --
if [ -n "$previous" ]; then set -- "$archive/domains.json"; fi
"$loans" archive "$work/record" "$@" > "$work/domains.json" || {
    echo 'checksum domain replay mismatch' >&2
    exit 1
}
mkdir -p "$destination"
cp -R "$stage/." "$destination/"
mv "$work/domains.json" "$destination/domains.json"
printf 'Verified CRC64 transfers: %s\n' "$(jq '.sites|length' "$work/record")"
