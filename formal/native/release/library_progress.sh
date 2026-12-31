#!/usr/bin/env bash
# Replay the linked library or index standalone proof receipts.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: library_progress.sh IMAGE CORE OUT'
    echo '       [--replay-scalars DIR | --index-replays MANIFEST [--allow-partial-index]]'
}
bad() { usage >&2; exit 2; }
image='' core='' out='' scalars='' manifest='' mode=index
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --allow-partial-index) mode=index-subset ;;
        --replay-scalars|--index-replays)
            [ "$#" -gt 1 ] && [ -n "$2" ] || bad
            if [ "$1" = --replay-scalars ]; then scalars=$2; else manifest=$2; fi
            shift ;;
        -*) bad ;;
        *)
            if [ -z "$image" ]; then image=$1
            elif [ -z "$core" ]; then core=$1
            elif [ -z "$out" ]; then out=$1
            else bad; fi ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
[ -z "$manifest" ] || [ -z "$scalars" ] || bad
[ -n "$manifest" ] || [ "$mode" = index ] || bad
mkdir -p "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
[ ! -d "$out/progress.json" ] || exit 1
tmp=$(mktemp -d "$out/.checking-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
work=$tmp/work
mkdir "$work"
cp "$core" "$work/core"
cp "$image" "$work/image"
cp "$here/progress_index/rules.json" "$work/rules"
build() {
    local label=${1##*/}
    mkdir "$tmp/$label"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$label/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$label" build >&2
    echo "$tmp/$label/target/debug/$label"
}
checker=${MAKOTO_PROGRESS_INDEX:-$(build progress_index)}
reader=${MAKOTO_IMAGE_READER:-$(build ../image)}
"$reader" index "$work/image" > "$work/index"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
if [ -n "$manifest" ]; then
    cp "$manifest" "$work/manifest"
    printf '%s' "$(CDPATH='' cd -- "$(dirname "$manifest")" && pwd -P)" > "$work/parent"
    "$checker" requests "$work" > "$work/requests"
    tables=${MAKOTO_CORE_TABLES:-}
    while IFS= read -r -d '' id; do
        IFS= read -r -d '' file
        absolute=$(realpath "$file")
        printf '%s' "$absolute" > "$work/report-$id"
    done < "$work/requests"
    "$checker" sources "$work" > "$work/sources"
    while IFS= read -r -d '' id; do
        IFS= read -r -d '' source
        if [ -n "$source" ]; then
            cp "$source" "$work/original-$id"
            if ! cmp -s "$work/original-$id" "$work/core"; then
                if [ -z "$tables" ]; then tables=$(build ../core_tables); fi
                if [ ! -f "$work/core-sorted" ]; then "$checker" canonical "$work/core" > "$work/core-sorted"; fi
                "$checker" canonical "$work/original-$id" > "$work/reference-sorted"
                "$tables" compare "$work/reference-sorted" "$work/core-sorted" > "$work/comparison-$id"
            fi
        fi
    done < "$work/sources"
    "$checker" "$mode" "$work" > "$tmp/progress.json"
    cmp "$manifest" "$work/manifest"
else
    cp "$here/progress_index/schedule.json" "$work/schedule"
    stage=$tmp/proofs-${tmp##*-}
    printf '%s' "${stage##*/}" > "$work/generation"
    mkdir "$stage"
    printf '%s' "$stage" > "$work/stage"
    if [ -n "$scalars" ]; then
        scalars=$(CDPATH='' cd "$scalars" && pwd -P)
        native=$here/..
        # shellcheck source=formal/native/release/literal_tools.sh
        . "$here/literal_tools.sh"
        MAKOTO_SLOT_CLAIMS=${MAKOTO_SLOT_CLAIMS:-$(literal_build release/slot_claims)}
        export MAKOTO_SLOT_CLAIMS
        "$MAKOTO_SLOT_CLAIMS" --catalog >"$work/catalog"
    fi
    printf '%s' "$scalars" >"$work/replay"
    "$checker" prepare "$work" >"$work/plan"
    "$checker" canonical "$work/core" >"$work/program"
    export MAKOTO_IMAGE_READER=$reader

    # The native planner supplies one NUL-separated argv per job. Each
    # command checks its own evidence before returning to the schedule.
    run_job() {
        local file=$work/job-$1-$2 arg driver
        local -a args
        args=()
        "$checker" "$1" "$work" "$2" >"$file" || return 1
        while IFS= read -r -d '' arg; do args+=("$arg"); done <"$file"
        set -- "${args[@]}"
        driver=$1
        shift
        case $driver in
            closed_calls) bash "$here/composition.sh" --closed "$@" ;;
            acyclic_progress) bash "$here/acyclic_progress.sh" "$@" ;;
            containers) sh "$here/containers.sh" "$@" >"$work/containers" ;;
            sha_tests) sh "$here/../sha_wrappers/check.sh" "$@" >"$work/sha_tests" ;;
            *) sh "$here/$driver.sh" "$@" ;;
        esac
    }
    # The first thirteen jobs have no cross-dependencies. Drain both
    # children on a failure before removing their shared private tree.
    pids=()
    drain() {
        local pid status=0
        for pid in "${pids[@]}"; do wait "$pid" || status=1; done
        pids=()
        return "$status"
    }
    jq -er '.parallel | keys[]' "$work/plan" >"$work/parallel"
    jq -er '.serial | keys[]' "$work/plan" >"$work/serial"
    while IFS= read -r index; do
        run_job parallel "$index" </dev/null >&2 &
        pids+=("$!")
        if [ "${#pids[@]}" = 2 ]; then drain; fi
    done <"$work/parallel"
    if [ "${#pids[@]}" != 0 ]; then drain; fi
    while IFS= read -r index; do
        run_job serial "$index" </dev/null >&2
    done <"$work/serial"
    "$checker" collect "$work" >"$work/checked"
    "$checker" fresh "$work" > "$tmp/progress.json"
fi
cmp "$image" "$work/image"
cmp "$core" "$work/core"
if [ -z "$manifest" ]; then
    cp "$tmp/progress.json" "$stage/progress.json"
    [ ! -e "$out/${stage##*/}" ] || exit 1
    mv "$stage" "$out/"
fi
mv -f "$tmp/progress.json" "$out/progress.json"
jq -r '"Full native progress proofs for \(.core_entries_with_full_progress) of \(.core_entries) Core entries"' "$out/progress.json"
