#!/bin/sh
# Bind the lifted array plans to the executable Core and linked words.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: array_read_progress.sh [--write | --encoder PAYLOAD | --slots | --containers] --image IMAGE --core CORE --out DIR'
}
bad() { usage >&2; exit 2; }
absolute() (CDPATH='' cd -- "$1" && pwd -P)
image='' core='' out='' payload='' mode=reader
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --write|--slots|--containers)
            [ "$mode" = reader ] || bad
            case "$1" in --write) mode=writer ;; *) mode=${1#--} ;; esac ;;
        --image|--core|--out|--encoder|--image=*|--core=*|--out=*|--encoder=*)
            key=$1
            case "$key" in
                *=*) value=${key#*=} ;;
                *) [ "$#" -gt 1 ] || bad; shift; value=$1 ;;
            esac
            [ -n "$value" ] || bad
            case "$key" in
                --image*) image=$value ;;
                --core*) core=$value ;;
                --out*) out=$value ;;
                --encoder*) [ "$mode" = reader ] || bad; mode=encoder; payload=$value ;;
            esac ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
if [ -n "$payload" ]; then payload=$(absolute "$payload"); fi
mkdir -p "$out"
out=$(absolute "$out")
work=$(mktemp -d "${TMPDIR:-/tmp}/array-progress.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(absolute "$work")
cp "$image" "$work/image"
cp "$core" "$work/core"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
entries=${MAKOTO_ARRAY_ENTRIES:-$(literal_build release/array_entries)}
if [ "$mode" != containers ]; then paths=${MAKOTO_ARRAY_PATHS:-$(literal_build release/array_paths)}; fi
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
if [ "$mode" != encoder ]; then plans=${MAKOTO_ARRAY_PLANS:-$(literal_build release/array_plans)}; fi
src=$release/array_paths
cd "$work"
ln -s "$out" out
printf '%s' "$mode" >kind
"$reader" ranges image core >ranges
if [ "$mode" = containers ]; then
    buffers=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
    calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
    "$tables" select core "$native/checked_buffers/array.json" >selected
    "$buffers" bind-array selected >ids
    "$entries" container-call >caller
    "$calls" rows caller >encoder-plan
    "$entries" writer >body
    "$plans" write body >write-plan
    "$entries" reader >body
    "$plans" read body >read-plan
    "$entries" containers >proposal
    "$buffers" arrays proposal "$native/Arrays.lean.inc" >out/ArrayCandidate.lean
    sh "$release/guard_observer/compile.sh" "$out/ArrayCandidate.lean" "$out" "$out:$formal/.lake/build/lib/lean" plain
    "$entries" counts
    printf '\n'
    exit 0
fi
deps=$out${payload:+:$payload}
compile() { sh "$release/guard_observer/compile.sh" "$out/$1.lean" "$out" "$deps"; }
if [ "$mode" = slots ]; then
    export MAKOTO_IMAGE_READER=$reader MAKOTO_ARRAY_ENTRIES=$entries MAKOTO_ARRAY_PATHS=$paths
    export MAKOTO_CORE_TABLES=$tables MAKOTO_ARRAY_PLANS=$plans
    progress() {
        sh "$release/array_read_progress.sh" --image image --core core --out "$out" "$@" >/dev/null
    }
    models() {
        sh "$release/link_slot_memory.sh" --models-only "$out"
        cp "$release/link_slot_memory_arguments.lean.inc" out/SlotArguments.lean
        compile SlotArguments
    }
    progress &
    read_job=$!
    progress --write &
    write_job=$!
    models &
    model_job=$!
    status=0
    for job in "$read_job" "$write_job" "$model_job"; do wait "$job" || status=$?; done
    [ "$status" = 0 ] || exit "$status"
    "$entries" reader >read-body
    "$entries" writer >write-body
    "$entries" mutation >bad
    if "$paths" compact bad >partial 2>refusal; then
        echo 'Compact one-past-end mutation accepted' >&2
        exit 1
    else
        [ "$?" = 1 ] && [ ! -s partial ] && grep -Fxq 'incorrect register or buffer offset' refusal ||
            { cat refusal >&2; exit 1; }
    fi
    "$entries" slots >claims
    "$paths" slots read-body write-body claims "$release/link_slot_memory_arrays.lean.inc" >packet
    module=ArrayStoreWindows
    file=link-slot-arrays
else
    "$entries" ordered >ordered
    "$paths" "$mode-core" ordered >selection
    jq -ecj '.[3]' selection >fragment
    "$tables" digest ordered fragment >binding
    "$entries" body >body
    case "$mode" in
        encoder)
            "$entries" callee >callee
            "$entries" metadata >metadata
            "$paths" bound-encoder body metadata callee "$payload/array-write-progress.json" \
                "$payload/ArrayWriteProgress.lean" "$payload/ArrayWriteProgress.olean" \
                "$release/encoder_array_progress.lean.inc" "$src/encoder.lean.inc" >packet
            module=EncoderArray
            file=encoder-array-progress ;;
        reader|writer)
            if [ "$mode" = reader ]; then
                direction='read'
                check=reader
                completion=reader
                module=ArrayReadProgress
            else
                direction='write'
                check=bound-writer
                completion=completion
                module=ArrayWriteProgress
            fi
            "$plans" "$direction" body >plan
            "$entries" metadata >metadata
            model=$release/array_${direction}_progress
            "$paths" "$check" body metadata "$model.lean.inc" "${model}_machine.lean.inc" \
                "$src/$completion.lean.inc" >packet
            file=array-$direction-progress ;;
    esac
fi
jq -erj '.[0]' packet >"out/$module.lean"
compile "$module"
"$entries" receipt >receipt
sed '1d' receipt >checked
mv checked "out/$file.json"
head -n1 receipt
