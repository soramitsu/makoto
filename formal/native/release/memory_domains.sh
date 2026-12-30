#!/bin/sh
# Regenerate the linked Darwin memory contract and every supporting module.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() { echo 'usage: memory_domains.sh --image IMAGE --core CORE --out DIR [--replay PREVIOUS]'; }
bad() { usage >&2; exit 2; }
absolute() (CDPATH='' cd -- "$1" && pwd -P)
image='' core='' out='' replay=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image|--core|--out|--replay|--image=*|--core=*|--out=*|--replay=*)
            key=$1
            case "$key" in
                *=*) value=${key#*=} ;;
                *) [ "$#" -ge 2 ] || bad; shift; value=$1 ;;
            esac
            [ -n "$value" ] || bad
            case "$key" in
                --image*) image=$value ;;
                --core*) core=$value ;;
                --out*) out=$value ;;
                --replay*) replay=$value ;;
            esac ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
if [ -n "$replay" ]; then
    prior=$(absolute "$(dirname "$replay")")
    replay=$prior/$(basename "$replay")
fi
mkdir -p "$out"
out=$(absolute "$out")
work=$(mktemp -d "${TMPDIR:-/tmp}/memory-domains.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(absolute "$work")
cp "$image" "$work/image"
cp "$core" "$work/core"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
memory=${MAKOTO_MEMORY_ENTRIES:-$(literal_build release/memory_entries)}
slices=${MAKOTO_COPY_ENTRIES:-$(literal_build release/copy_entries)}
copy=${MAKOTO_TEXT_COPY:-$(literal_build text_copy)}
checker=${MAKOTO_COPY_PATHS:-$(literal_build release/copy_paths)}
padding=${MAKOTO_PADDING_EFFECTS:-$(literal_build padding_effects)}
sha=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
cd "$work"
# shellcheck source=formal/native/release/prefix_entries/prepare.sh
. "$release/prefix_entries/prepare.sh"
prefix_bind
prefix_field
"$tables" select core "$release/field_trace/prefix.json" >selected
"$field" bind-prefix selected >prefix
"$field" guards observed >terms
"$paths" guards terms >guards
prefix_bulk
compile=$release/guard_observer/compile.sh
stage=$work/checked
mkdir -p "$stage/field-overlap" "$stage/bulk-prefix"
writer() (
    folder=$stage/$2
    "$memory" "$1" >"$1.lemmas"
    "$lengths" prove "$1.lemmas" "$native/LengthWrite.lean.inc" >"$folder/LengthWriteCandidate.lean"
    sh "$compile" "$folder/LengthWriteCandidate.lean" "$folder" "$folder:$formal/.lake/build/lib/lean" plain
)
slice() (
    export MAKOTO_IMAGE_READER=$reader MAKOTO_TEXT_COPY=$copy
    sh "$native/text_copy.sh" --payload --core core --image image --output "$stage/full-slice" >payload.header
    "$slices" payload >payload
    "$slices" payload-metadata >meta
    for kind in zero positive; do "$copy" "$kind" meta payload >"payload.$kind"; done
)
finalizers() (
    "$reader" index image >index
    jq -ec '{imports}' links >imports
    for name in sha2 sha512; do
        "$memory" "$name-clear" >function
        "$padding" shape function >"$name.clear"
        "$memory" "$name-body" >final
        "$memory" "$name-meta" >metadata
        "$sha" final-zero image index imports metadata final >"$name.zero"
    done
)
writer field field-overlap &
field_pid=$!
writer bulk bulk-prefix &
bulk_pid=$!
slice &
slice_pid=$!
finalizers &
sha_pid=$!
status=0
for job in "$field_pid" "$bulk_pid" "$slice_pid" "$sha_pid"; do wait "$job" || status=$?; done
[ "$status" -eq 0 ] || exit "$status"

"$memory" claims >claims
model=$release/memory_domains.lean.inc
"$checker" memory claims "$model" >"$stage/MemoryDomains.lean"
sh "$compile" "$stage/MemoryDomains.lean" "$stage"
set -- "$stage/MemoryDomains.lean" "$stage/field-overlap/LengthWriteCandidate.lean" \
    "$stage/bulk-prefix/LengthWriteCandidate.lean" "$stage/full-slice/CopyCandidate.lean"
if [ -n "$replay" ]; then
    set -- "$@" "$replay" "$prior/MemoryDomains.lean" "$prior/field-overlap/LengthWriteCandidate.lean" \
        "$prior/bulk-prefix/LengthWriteCandidate.lean" "$prior/full-slice/CopyCandidate.lean"
fi
"$checker" memory-report claims "$model" image core "$@" >report
"$memory" receipt >receipt
sed '1d' receipt >memory-domains.json
# Preserve the previous archive even for an in-place replay until all four
# proof sources and the old receipt have been compared.
cp -R "$stage/." "$out/"
mv memory-domains.json "$out/memory-domains.json"
head -n 1 receipt
