#!/bin/sh
# Bind all twelve reader traces once. Reuse each trace for the projected
# return theorem and for the independent transfer-domain scan.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() { echo 'usage: reader_observations.sh --image IMAGE --core CORE --out DIR [--replay MANIFEST]'; }
bad() { usage >&2; exit 2; }
image='' core='' out='' replay=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image|--core|--out|--replay)
            [ "$#" -ge 2 ] && [ -n "$2" ] || bad
            case "$1" in
                --image) image=$2 ;;
                --core) core=$2 ;;
                --out) out=$2 ;;
                --replay) replay=$2 ;;
            esac
            shift ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/linked-readers.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
cp "$image" "$work/image"
cp "$core" "$work/core"
compare=manifest
if [ -n "$replay" ]; then cp "$replay" "$work/previous"; compare=replay; fi
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
entries=${MAKOTO_READER_ENTRIES:-$(literal_build release/reader_entries)}
trace=${MAKOTO_READER_CALLS:-$(literal_build release/reader_calls)}
domains=${MAKOTO_READER_DOMAINS:-$(literal_build release/reader_domains)}
tags=${MAKOTO_TAGGED_READ:-$(literal_build tagged_read)}
encoder=${MAKOTO_ENCODER_CALLS:-$(literal_build encoder_calls)}
lengths=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
stage=$work/proofs
mkdir -p "$stage/collections" "$stage/tags" "$stage/spans/spans" "$stage/spans/text-forwarding" "$stage/reader-domains"
cd "$work"
"$reader" ranges image core >ranges
"$tables" select core "$native/checked_calls/span.json" >selection
"$calls" bind selection >ids
for i in 0 1 2 3 4 5 6 7 8 9 10 11; do
    printf '%s' "$i" >kind
    "$entries" metadata >args
    "$entries" body >body
    "$trace" rows args body >"plan.$i"
done
"$tables" select core "$native/checked_calls/collection.json" >collections
"$entries" collections >projection
"$calls" project collections projection >"$stage/collections/CollectionCases.lean"
"$tables" select core "$native/checked_calls/tagged.json" ranges image >tag-selection
"$entries" tags >projection
"$calls" tag-project tag-selection projection >tag-result
head -n1 tag-result >tag-counts
tail -n +2 tag-result >tag-cases
"$tags" project tag-cases "$native/TaggedRead.lean.inc" >"$stage/tags/TaggedRead.lean"
"$tables" select core "$native/checked_calls/encoder.json" ranges image >encoder-selection
"$calls" encoders encoder-selection >encoder-cases
"$tables" select core "$native/checked_calls/span.json" ranges image >span-selection
"$entries" span >projection
"$calls" span-project span-selection "$native/SpanCalls.lean.inc" projection >span-result
head -n1 span-result >span-counts
tail -n +2 span-result >"$stage/spans/spans/SpanCallCandidate.lean"
"$entries" encoder >caller
"$encoder" caller >rows
"$entries" values >values
"$trace" text values >proof
jq -nc --rawfile proof proof '[$proof]' >lemmas
"$lengths" prove lemmas "$native/LengthWrite.lean.inc" >"$stage/spans/text-forwarding/LengthWriteCandidate.lean"
"$entries" domains >observations
"$entries" code >code
"$domains" observations code "$release/container_domains.lean.inc" >packet
"$entries" "$compare" >manifest
jq -erj '.[1]' packet >"$stage/reader-domains/ReaderDomains.lean"
"$entries" summary >summary

module() {
    dir=$stage/$1
    source=${3:-$dir}
    sh "$release/guard_observer/compile.sh" "$source/$2.lean" "$dir" "$dir:$formal/.lake/build/lib/lean" plain
}
module collections Collections "$native"
module collections CollectionCases
module tags TaggedRead
module spans/spans TextCopy "$native"
module spans/spans SpanCallCandidate
module spans/text-forwarding LengthWriteCandidate
sh "$release/guard_observer/compile.sh" "$stage/reader-domains/ReaderDomains.lean" "$stage/reader-domains"
printf '\n' >>manifest
mv manifest "$stage/reader-domains/domains.json"
cp -R "$stage/." "$out/"
cat summary
printf '\n'
