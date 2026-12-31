#!/usr/bin/env bash
# Transport immutable inputs between independent proof producers. Makoto
# checks the selected names, prerequisite sets, observations and linked
# coverage before the generation becomes visible.
set -euo pipefail
bad() { echo 'invalid effect arguments, see normal_effects.sh --help' >&2; exit 2; }
native=$(cd -- "$(dirname "$0")/../.." && pwd -P)
root=$(cd -- "$native/../.." && pwd -P)
python=${PYTHON:-python3}
portable=0
previous= archive= scalar= encoder= replay=
case ${1-} in
    --release-observers)
        [[ $# -ge 2 ]] || bad
        base=$(cd -- "$2" && pwd -P)
        stage=$base/proofs
        image=$stage/build/library.dylib
        core=$stage/build/library.core.json
        definitions=$stage/PackageDefs.lean
        portable=1
        shift 2 ;;
    *)
        [[ $# -ge 4 ]] || bad
        image=$1 core=$2 definitions=$3
        mkdir -p -- "$4"
        base=$(cd -- "$4" && pwd -P)
        shift 4 ;;
esac
while [[ $# -gt 0 ]]; do
    [[ $# -ge 2 && -n $2 ]] || bad
    case "$1" in
        --replay) previous=$2 ;;
        --witnesses) [[ $portable = 0 ]] || bad; archive=$2 ;;
        --replay-scalar) [[ $portable = 1 ]] || bad; scalar=$2 ;;
        --replay-encoder) [[ $portable = 1 ]] || bad; encoder=$2 ;;
        *) bad ;;
    esac
    shift 2
done
work=$(mktemp -d "$base/.checking-XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
if [[ $portable = 0 ]]; then stage=$work/proofs; fi
mkdir -p "$stage" "$work/rows"
cp "$image" "$work/image"
cp "$core" "$work/core"
MAKOTO_PROOF_SOURCES=${MAKOTO_PROOF_SOURCES:-$(literal_build proof_sources)}
MAKOTO_EFFECT_GROUPS=${MAKOTO_EFFECT_GROUPS:-$(literal_build release/effect_groups)}
MAKOTO_STRING_EVIDENCE=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
export MAKOTO_PROOF_SOURCES MAKOTO_EFFECT_GROUPS MAKOTO_STRING_EVIDENCE MAKOTO_IMAGE_READER
checker=$MAKOTO_EFFECT_GROUPS
"$MAKOTO_PROOF_SOURCES" release "$root" >"$work/before"
"$MAKOTO_STRING_EVIDENCE" canonical "$work/core" >"$work/program"
if [[ -n $previous ]]; then
    previous=$(realpath "$previous")
    cp "$previous" "$work/prior"
    leaf=$("$MAKOTO_STRING_EVIDENCE" directory "$work/prior")
    replay=$(dirname "$previous")/$leaf
    archive=${archive:-$replay}
    scalar=${scalar:-$replay/core/core-results.json}
    encoder=${encoder:-$replay/encoder/core-results.json}
fi
if [[ -n $archive ]]; then
    bash "$release/effect_groups/witnesses.sh" "$archive" "$work/witnesses"
    export MAKOTO_CORE_WITNESS_INDEX="$work/witnesses"
fi
"$python" -IB "$native/core_verify.py" --effect-catalog >"$work/catalog"
verify_entries() {
    local key=$1 directory=$2 retained=$3 name
    local -a args=(--object "$work/image" --core "$work/core" --output "$stage/$directory")
    jq -aeS --arg key "$key" '.[$key]' "$work/catalog" >"$work/selected-$key"
    jq -er '.[]' "$work/selected-$key" >"$work/names-$key"
    while IFS= read -r name; do args+=(--only "$name"); done <"$work/names-$key"
    if [[ -n $retained ]]; then args+=(--replay "$retained"); fi
    "$python" -IB "$native/core_verify.py" "${args[@]}"
    "$checker" checked-entries "$work/selected-$key" "$stage/$directory/core-results.json" >"$work/rows/$key"
}
crc() {
    local wrapper=$stage/crc64-wrapper
    local -a args=(--image "$work/image" --symbol _mk_crc64_xz_copy --receipt "$work/helper" --mutations)
    if [[ $portable = 0 ]]; then
        wrapper=$stage/crc64/wrapper
        mkdir -p "$stage/crc64"
        args+=(--proof-dir "$stage/crc64/helper")
    fi
    sh "$native/crc64_edges.sh" "${args[@]}" >&2
    "$checker" report-file "$work/helper" >"$work/helper.json"
    sh "$release/checksum_domains.sh" --image "$work/image" --core "$work/program" \
        --out "$wrapper" --helper "$work/helper" >"$work/wrapper"
    { printf '['; cat "$work/wrapper"; printf ']'; } >"$work/rows/crc64"
    if [[ $portable = 0 ]]; then
        cp "$work/helper.json" "$stage/crc64/helper.json"
    else
        cp "$work/helper.json" "$base/helper.json"
        "$checker" report-file "$work/wrapper" >"$base/wrapper.json"
    fi
}
leaf() {
    sh "$release/normal_effects.sh" "$1" "$work/image" "$work/program" "$2" >"$work/rows/$1"
}
frames() {
    sh "$release/normal_effects.sh" frames "$work/image" "$work/core" "$definitions" "$stage/frames" >"$work/rows/frames"
}
fields() {
    sh "$release/fields.sh" --effects "$work/image" "$work/core" "$stage/fields" >"$work/rows/fields"
}
controls() {
    local artifact=$stage/source/norito.core family
    local observer=$native/saniwa/verify.sh
    sh "$release/control_bounds.sh" --image "$work/image" --core "$work/program" \
        --mode widths --out "$stage/progress" >&2
    "$checker" report-file "$stage/progress/progress.json" >"$base/progress.json"
    for family in guards entry widths tails padding; do
        sh "$observer" --controls "$family" "$work/image" "$artifact" \
            "$stage/${family%s}-mutations" --receipt "$work/$family.json" >&2
    done
    sh "$observer" --observe-span-effects "$work/image" "$artifact" \
        "$stage/source/norito.ofuda" "$stage/saniwa-spans/native.a2.json" "$base/spans.json" \
        "$stage/span-mutations" "$work/spans.json" "$base/span-domain.json" >&2
    {
        printf '{"scalar_entries":'; cat "$work/entry.json"
        printf ',"widths_and_loops":'; cat "$work/widths.json"
        printf ',"tails":'; cat "$work/tails.json"
        printf ',"padding":'; cat "$work/padding.json"
        printf ',"spans":'; cat "$work/spans.json"; printf '}'
    } >"$work/changes"
    "$checker" report-file "$work/changes" >"$base/mutations.json"
    cp "$work/guards.json" "$base/guard-changes.json"
    cp "$work/selected-core" "$base/selected.json"
    cp "$base/portable.json" "$work/rows/saniwa-a2"
}
if [[ $portable = 0 ]]; then
    # Bound the number of simultaneous jobs to three. All dependencies
    # across families pass through the checked name sets below.
    ( leaf crc16 "$stage/crc16"; leaf text "$stage"; leaf sha "$stage"; frames ) &
    a=$!
    ( leaf literals "$stage/literals"; fields; crc ) &
    b=$!
    ( verify_entries core core "$scalar"; verify_entries encoder encoder "$encoder" ) >&2 &
    c=$!
    failed=0
    for pid in "$a" "$b" "$c"; do wait "$pid" || failed=1; done
    [[ $failed = 0 ]] || exit 1
else
    verify_entries core scalar "$scalar" >"$stage/scalar.log" 2>&1
    verify_entries encoder encoder "$encoder" >&2
    crc
    controls
    leaf crc16 "$work/crc16"
    leaf text "$stage"
    leaf sha "$stage"
    frames
    leaf literals "$stage/literals"
    fields
fi
gather() {
    if [[ $portable = 1 ]]; then "$checker" "$1" "$work" --portable
    else "$checker" "$1" "$work"; fi
}
gather leaf-names >"$work/available"
set -- --image "$work/image" --core "$work/program" --out "$stage/containers" --all "$work/available"
if [[ -n $replay ]]; then set -- "$@" --replay "$replay/containers/reader-domains/domains.json"; fi
sh "$release/containers.sh" "$@" >"$work/rows/containers"
gather unit-names >"$work/units"
sh "$release/normal_effects.sh" closed "$work/image" "$work/program" \
    "$stage/closed" "$work/units" >"$work/rows/closed"
gather groups >"$work/groups"
index() { sh "$release/effect_groups/archive.sh" "$1" "$work/image" "$work/core" "$work/groups" "${@:2}"; }
if [[ $portable = 0 ]]; then
    for row in "$work"/rows/*.json; do
        family=${row##*/}
        mkdir -p "$stage/${family%.json}"
        mv "$row" "$stage/${family%.json}/entries.json"
    done
    set -- "$stage"
    if [[ -n $previous ]]; then set -- "$@" "$previous"; fi
    index index "$@" >"$work/report"
else
    if [[ -n $previous ]]; then index replay "$previous" >&2; fi
    index portable "$stage" "$base"
fi
cmp "$image" "$work/image"
cmp "$core" "$work/core"
if [[ -n $previous ]]; then cmp "$previous" "$work/prior"; fi
"$MAKOTO_PROOF_SOURCES" release "$root" >"$work/after"
cmp "$work/before" "$work/after"
if [[ $portable = 0 ]]; then
    generation=proofs-${work##*-}
    [[ ! -e $base/$generation ]] || exit 1
    "$checker" publish "$stage/normal-effects.json" "$generation" >"$work/receipt"
    count=$(jq -er .core_entries "$work/receipt")
    sh "$native/proof_store.sh" pack "$stage"
    mv "$stage" "$base/$generation"
    mv "$work/receipt" "$base/normal-effects.json"
    echo "Checked native return and effect obligations for $count Core entries."
fi
