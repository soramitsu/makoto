#!/bin/sh
# Bind independent prefix readers, writers and bulk calls to the same
# checked image used for the release's normal-return composition.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() { echo 'usage: containers.sh (--writers | --readers | --bulk | --all AVAILABLE [--replay MANIFEST]) --image IMAGE --core CORE --out DIR'; }
bad() { usage >&2; exit 2; }
mode='' image='' core='' out='' replay=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --all)
            [ -z "$mode" ] && [ "$#" -ge 2 ] && [ -n "$2" ] || bad
            mode=all; available=$2; shift ;;
        --replay) [ "$#" -ge 2 ] && [ -n "$2" ] || bad; replay=$2; shift ;;
        --writers|--readers|--bulk) [ -z "$mode" ] || bad; mode=${1#--} ;;
        --image|--core|--out)
            [ "$#" -ge 2 ] && [ -n "$2" ] || bad
            case "$1" in --image) image=$2 ;; --core) core=$2 ;; --out) out=$2 ;; esac
            shift ;;
        *) bad ;;
    esac
    shift
done
[ -n "$mode" ] && [ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
[ "$mode" = all ] || [ -z "$replay" ] || bad
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/linked-containers.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
cp "$image" "$work/image"
cp "$core" "$work/core"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
if [ "$mode" = all ]; then
    cp "$available" "$work/available"
    set --
    if [ -n "$replay" ]; then
        cp "$replay" "$work/previous"
        set -- --replay previous
    fi
    effects=${MAKOTO_EFFECT_GROUPS:-$(literal_build release/effect_groups)}
    MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    MAKOTO_CONTAINER_ENTRIES=${MAKOTO_CONTAINER_ENTRIES:-$(literal_build release/container_entries)}
    MAKOTO_FIELD_TRACE=${MAKOTO_FIELD_TRACE:-$(literal_build release/field_trace)}
    MAKOTO_LENGTH_WRITE=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
    MAKOTO_CHECKED_CALLS=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
    MAKOTO_CHECKED_BUFFERS=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
    export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_CONTAINER_ENTRIES MAKOTO_FIELD_TRACE
    export MAKOTO_LENGTH_WRITE MAKOTO_CHECKED_CALLS MAKOTO_CHECKED_BUFFERS
    cd "$work"
    "$MAKOTO_IMAGE_READER" ranges image core >ranges
    "$MAKOTO_IMAGE_READER" linkage image >links
    for family in writers readers bulk; do
        sh "$release/containers.sh" "--$family" --image image --core core --out "stage/$family" >"$family"
    done
    sh "$release/array_read_progress.sh" --containers --image image --core core --out stage/arrays >arrays
    sh "$release/reader_observations.sh" --image image --core core --out stage "$@" >observations
    jq -cs --slurpfile a available 'if ($a|length)==1 and length==5 then
         {available:$a[0],groups:(.[:4]+.[4])} else error("invalid container inputs") end' \
         writers readers bulk arrays observations >request
    "$effects" linked request core ranges links image >rows
    cp -R stage/. "$out/"
    cat rows
    printf '\n'
    exit 0
fi
collect=${MAKOTO_CONTAINER_ENTRIES:-$(literal_build release/container_entries)}
cd "$work"
if [ "$mode" = bulk ]; then
    # shellcheck source=formal/native/release/prefix_entries/prepare.sh
    . "$release/prefix_entries/prepare.sh"
    prefix_bind
    memory=${MAKOTO_MEMORY_ENTRIES:-$(literal_build release/memory_entries)}
    "$field" widths >widths
    prefix_bulk
    "$memory" bulk >lemmas
    summary=bulk-counts
else
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    "$reader" ranges image core >ranges
    if [ "$mode" = writers ]; then
        field=${MAKOTO_FIELD_TRACE:-$(literal_build release/field_trace)}
        lengths=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
        writers=${MAKOTO_PREFIX_WRITERS:-$(literal_build release/prefix_writers)}
        "$tables" select core "$release/field_trace/prefix.json" >selection
        "$field" bind-prefix selection >ids
        "$field" widths >widths
        "$collect" writers >routines
        "$writers" writers routines >writers
        "$collect" lemmas >lemmas
        summary=writer-counts
    else
        decoder=${MAKOTO_PREFIX_PATHS:-$(literal_build release/prefix_paths)}
        read_lengths=${MAKOTO_LENGTH_READ:-$(literal_build length_read)}
        "$tables" select core "$release/container_entries/readers.json" >selection
        "$collect" wrappers >request
        "$decoder" wrappers request >wrappers
        "$collect" body >body
        "$decoder" container body "$release/prefix_paths/bounds.lean.inc" >decoder
        jq -ec '.[0]' decoder >actions
        "$read_lengths" --theorem actions "$native/LengthRead.lean.inc" >"$out/LengthReadCandidate.lean"
        jq -erj '.[1]' decoder >>"$out/LengthReadCandidate.lean"
        summary=reader-counts
    fi
fi
if [ "$mode" = readers ]; then
    name=LengthReadCandidate
else
    name=LengthWriteCandidate
    "$lengths" prove lemmas "$native/LengthWrite.lean.inc" >"$out/$name.lean"
fi
sh "$release/guard_observer/compile.sh" "$out/$name.lean" "$out" "$out:$formal/.lake/build/lib/lean" plain
"$collect" "$summary"
printf '\n'
