#!/usr/bin/env bash
# Regenerate every call-site domain from one source-bound library, or
# replay the independent site index over retained observations.
set -euo pipefail
usage() {
    cat <<'HELP'
usage: composition.sh --library DIR --out DIR [--package DIR] [--compiler MAKOTOC]
       [--kamotsu KAMOTSU] [--policy FILE --reviews DIR] [--replay PROOFS]
       composition.sh --index-replays MANIFEST --image IMAGE --core CORE --out DIR
       composition.sh --closed --image IMAGE --core CORE --out DIR
       composition.sh --forward --image IMAGE --core CORE --out DIR [--replay REPORT]
HELP
}
bad() { usage >&2; exit 2; }
absolute() { case $1 in /*) printf '%s\n' "$1" ;; *) printf '%s/%s\n' "$PWD" "$1" ;; esac; }
native=$(cd -- "$(dirname "$0")/.." && pwd -P)
root=$(cd -- "$native/../.." && pwd -P)
release=$native/release
compiler=${MAKOTOC:-makotoc}
verifier=${KAMOTSU:-kamotsu}
package=$root/libraries/norito
out= image= core= policy= reviews= previous= action=
while [[ $# -gt 0 ]]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --closed|--forward) [[ -z $action ]] || bad; action=${1#--}; shift; continue ;;
        --*=*) pair=$1; shift; set -- "${pair%%=*}" "${pair#*=}" "$@" ;;
    esac
    [[ $# -ge 2 && -n $2 ]] || bad
    path=$(absolute "$2")
    case $1 in
        --library) [[ -z $action ]] || bad; action=library; library=$path ;;
        --index-replays) [[ -z $action ]] || bad; action=index; manifest=$path ;;
        --image) image=$path ;;
        --core) core=$path ;;
        --out) out=$path ;;
        --replay) previous=$path ;;
        --compiler) compiler=$path ;;
        --kamotsu) verifier=$path ;;
        --package) package=$path ;;
        --policy) policy=$path ;;
        --reviews) reviews=$path ;;
        *) bad ;;
    esac
    shift 2
done
[[ -n $out && -n $action ]] || bad
mkdir -p "$out"
out=$(cd -- "$out" && pwd -P)
if [[ $action != library ]]; then
    [[ -n $image && -n $core && -z $policy$reviews ]] || bad
    case $action in
        closed)
            [[ -z $previous ]] || bad
            exec bash "$release/fixture_progress/check.sh" closed "$image" "$core" "$out" ;;
        forward)
            set -- --image "$image" --core "$core" --out "$out"
            if [[ -n $previous ]]; then set -- "$@" --replay "$previous"; fi
            exec sh "$release/forward_domains.sh" "$@" ;;
        index)
            [[ -z $previous ]] || bad
            bash "$release/composition_index.sh" "$image" "$core" "$manifest" "$out" >/dev/null ;;
    esac
else
    [[ -z $image$core ]] || bad
    [[ -z $policy$reviews || ( -n $policy && -n $reviews ) ]] || bad
    work=$(mktemp -d "$out/.checking-XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    # shellcheck source=formal/native/release/literal_tools.sh
    . "$release/literal_tools.sh"
    sources=${MAKOTO_PROOF_SOURCES:-$(literal_build proof_sources)}
    "$sources" composition "$root" >"$work/before"
    guard=${MAKOTO_GUARD_INVENTORY:-$(literal_build release/guard_inventory)}
    suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
    revision=${MAKOTO_REVISION:-$(literal_build release/revision)}
    MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    export MAKOTO_CORE_TABLES MAKOTO_IMAGE_READER
    case $verifier in */*) verifier=$(realpath "$verifier") ;; esac
    stage=$work/proofs
    leaf=proofs-${work##*-}
    mkdir -p "$stage/source" "$work/ready/build"
    ofuda=$stage/source/norito.ofuda
    artifact=$stage/source/norito.core
    cp "$library/source/norito.ofuda" "$ofuda"
    cp "$library/source/norito.core" "$artifact"
    cp -RP "$library/source/norito.evidence" "$stage/source/"
    sh "$native/linked_library.sh" --out "$stage/build" --compiler "$compiler" \
        --ofuda "$ofuda" --artifact "$artifact" --package "$package" --release \
        --image "$library/build/library.dylib" >"$work/build.json"
    image=$stage/build/library.dylib
    core=$stage/build/library.core.json
    program=$work/program
    "$suite" canonical "$core" >"$program"
    printf '["simdutf8::valid_utf8"]' >"$work/available"

    source_check() (
        cd "$root"
        set --
        if [[ -n $policy ]]; then set -- --policy "$policy" --reviews "$reviews"; fi
        KAMOTSU_JOBS=${KAMOTSU_JOBS:-10} "$verifier" --message-format json \
            --package "$package" verify "$ofuda" "$artifact" "$@" >"$stage/source-replay.log" 2>&1
    )
    retained() {
        local path=$1
        shift
        if [[ -n $previous ]]; then set -- "$@" --replay "$previous/$path"; fi
        "$@"
    }
    domain() {
        local checker=$1 folder=$2 replay=$3
        retained "$replay" sh "$release/$checker.sh" --image "$image" --core "$core" --out "$stage/$folder"
    }
    # Independent work shares only immutable image and Core snapshots.
    # Each lane fails on its first error. Drain all three before indexing.
    (
        source_check
        sh "$release/failure_flow.sh" --mode canaries "$image" "$stage/guards"
        sh "$release/sha_loans.sh" loans "$image" "$program" "$stage/sha"
        retained bounds/bounds.json sh "$release/control_bounds.sh" \
            --image "$image" --core "$program" --out "$stage/bounds"
        bash "$release/fixture_progress/check.sh" closed "$image" "$program" "$stage/fixtures"
        domain forward_domains forward forward/domains.json
        sh "$release/sha_ranks.sh" loops "$image" "$program" "$stage/sha-loops"
    ) >&2 &
    first=$!
    (
        retained containers/reader-domains/domains.json sh "$release/containers.sh" \
            --image "$image" --core "$program" --out "$stage/containers" --all "$work/available"
        retained frame-fixtures/fixture-domains.json sh "$release/frame_seal_progress.sh" \
            --entry domains "$image" "$core" "$stage/frame-fixtures"
        domain checksum_domains crc crc
        retained frame sh "$release/frame_seal_progress.sh" --entry public "$image" "$program" "$stage/frame"
        sh "$release/sha_loans.sh" domains "$image" "$program" "$stage/sha-final"
    ) >&2 &
    second=$!
    (
        retained literal sh "$release/literal_format_progress.sh" --domains "$image" "$program" "$stage/literal"
        sh "$release/utf8_progress.sh" --mode imports --image "$image" --core "$program" --out "$stage/text"
        bash "$release/fixture_progress/check.sh" text --domains-only "$image" "$program" "$stage/text-fixtures"
        domain memory_domains memory memory/memory-domains.json
    ) >&2 &
    third=$!
    failure=0
    for job in "$first" "$second" "$third"; do wait "$job" || failure=1; done
    if [[ $failure = 1 ]]; then tail -c 4000 "$stage/source-replay.log" >&2; exit 1; fi

    "$suite" canonical "$stage/guards/guards.json" >"$work/guards"
    sh "$release/return_sites.sh" probes "$image" "$work/guards" "$stage/probes" >&2
    "$guard" regenerated "$release/composition_controls/sources.json" "$stage" >"$work/checks"
    "$MAKOTO_IMAGE_READER" index "$image" >"$work/index"
    "$MAKOTO_IMAGE_READER" entries "$image" "$program" >"$work/entries"
    "$MAKOTO_IMAGE_READER" linkage "$image" >"$work/linkage"
    "$guard" metadata "$work/index" "$image" "$work/entries" "$work/linkage" >"$work/metadata"
    "$guard" compose "$work/metadata" "$program" "$image" "$work/checks" >"$work/packet"
    "$MAKOTO_CORE_TABLES" source "$core" "$artifact" "$ofuda" "$stage/source-replay.log" >"$work/identity"
    "$suite" canonical "$artifact" >"$work/canonical"
    "$MAKOTO_CORE_TABLES" compare "$program" "$work/canonical" >"$work/transfer"
    "$MAKOTO_IMAGE_READER" linked "$image" "$core" "$image" "$artifact" >"$work/linked"
    "$revision" binding "$work/identity" "$work/linked" "$work/transfer" >"$work/binding"
    "$sources" composition "$root" >"$work/after"
    cmp "$work/before" "$work/after"
    "$guard" fresh "$work/packet" "$work/binding" "$work/build.json" "$ofuda" \
        "$work/before" "$leaf" "$work/ready" >"$work/result"
    mv "$work/ready/build/build.json" "$stage/build/build.json"
    for name in verification-sources calls imports composition; do
        mv "$work/ready/$name.json" "$stage/$name.json"
    done
    [[ ! -e $out/$leaf ]] || exit 1
    cp "$stage/composition.json" "$work/public"
    mv "$stage" "$out/$leaf"
    mv "$work/public" "$out/composition.json"
fi
jq -er '"Checked call-site evidence for \(.internal_transfers_with_evidence) of \(.internal_transfers) linked internal transfers"' "$out/composition.json"
