#!/bin/sh
# Bind the signed field routines, replay each path and check the generated
# Lean modules before publishing the proof receipt.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
native=$here/..
usage() {
    echo 'usage: fields.sh (--progress | --encoder PAYLOAD | --checked | --effects) IMAGE CORE OUT'
}
bad() { usage >&2; exit 2; }
case ${1-} in
    -h|--help) usage; exit 0 ;;
    --progress|--checked|--effects) [ "$#" -eq 4 ] || bad; mode=${1#--}; shift ;;
    --encoder) [ "$#" -eq 5 ] || bad; payload=$(CDPATH='' cd -- "$2" && pwd); shift 2; mode=encoder ;;
    *) bad ;;
esac
tmp=$(mktemp -d)
receipt=''
trap 'rm -rf "$tmp"; if [ -n "$receipt" ]; then rm -f "$receipt"; fi' EXIT
trap 'exit 1' HUP INT TERM
cp -- "$1" "$tmp/library"
cp -- "$2" "$tmp/core"
mkdir -p -- "$3"
out=$(CDPATH='' cd -- "$3" && pwd)
build() {
    package=$1
    name=${package##*/}
    mkdir "$tmp/$name"
    cp -R "$package/Kamotsu.toml" "$package/src" "$tmp/$name/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
    printf '%s\n' "$tmp/$name/target/debug/$name"
}
# The suite reuses binaries compiled from this checkout for each proof worker.
reader=${MAKOTO_IMAGE_READER:-$(build "$native/image")}
tables=${MAKOTO_CORE_TABLES:-$(build "$native/core_tables")}
buffers=${MAKOTO_CHECKED_BUFFERS:-$(build "$native/checked_buffers")}
trace=${MAKOTO_FIELD_TRACE:-$(build "$here/field_trace")}
paths=${MAKOTO_FIELD_PATHS:-$(build "$here/field_paths")}
if [ "$mode" != progress ]; then calls=${MAKOTO_CHECKED_CALLS:-$(build "$native/checked_calls")}; fi
cd "$tmp"
"$reader" ranges library core > ranges.json
"$reader" linkage library > linkage.json
"$tables" select core "$native/checked_buffers/fields.json" ranges.json library > selected
"$buffers" bind-fields selected > ids
"$paths" cases > catalog
"$trace" payload selected > body

# The local marker proof and the release overlap proof share two sets
# of actual wrapper states, obtained from the independent caller checker.
if [ "$mode" = effects ] || [ "$mode" = checked ]; then
    "$trace" packet selected > mark
    "$trace" seal-packet selected > seal-call
    "$calls" rows mark > finished
    "$calls" rows seal-call > sealed
    "$trace" states selected finished sealed > states.json
    module() (
        folder=$1
        name=$2
        cd "$here/../../lean"
        export LEAN_PATH="$folder:$PWD/.lake/build/lib/lean"
        lake env lean -DwarningAsError=true -R "$folder" -o "$folder/$name.olean" "$folder/$name.lean" >&2
        lake env leanchecker "$name" >&2
    )
    if [ "$mode" = checked ]; then
        "$trace" reserve selected > reserve.json
        "$trace" begin selected > begin.json
        "$trace" patch selected linkage.json > patch.json
        for check in reserve begin patch; do
            "$buffers" "$check" "$check.json" > "$check-count"
        done
        "$buffers" fields states.json "$native/FieldMarks.lean.inc" > "$out/FieldMarksCandidate.lean"
        module "$out" FieldMarksCandidate
        "$trace" counts selected reserve-count begin-count patch-count
        exit 0
    fi
    "$tables" select core "$here/field_trace/prefix.json" > prefix
    "$trace" bind-prefix prefix > prefix-ids
    "$trace" meta selected linkage.json > metadata
    "$trace" observe metadata body catalog > observed
    "$trace" guards observed > guards.json
    "$paths" guards guards.json > goals
    "$trace" facts selected linkage.json observed > facts.json
    "$trace" wrapper selected > wrapper.bin
    "$trace" seal selected > seal.bin
    "$paths" edits facts.json body wrapper.bin seal.bin > edits.json
    mkdir -p "$out/patch" "$out/wrappers"
    "$trace" overlap goals "$native/LengthWrite.lean.inc" "$here/field_paths/partition.lean.inc" \
        > "$out/patch/LengthWriteCandidate.lean"
    "$buffers" fields-release states.json "$native/FieldMarks.lean.inc" "$here/FieldRelease.lean.inc" \
        > "$out/wrappers/FieldMarksCandidate.lean"
    module "$out/patch" LengthWriteCandidate
    module "$out/wrappers" FieldMarksCandidate

    # Only the checker that accepted the original body can count a
    # rejection. Setup errors, crashes and partial output fail this run.
    control() {
        diagnostic=$1
        shift
        if "$@" > response 2> error; then
            printf 'false'
        else
            status=$?
            if [ "$status" != 1 ] || [ -s response ] || ! grep -Fxq "$diagnostic" error; then
                cat error >&2
                exit 1
            fi
            printf 'true'
        fi
    }
    {
        printf '['
        for i in 0 1 2 3 4 5 6 7 8; do
            [ "$i" = 0 ] || printf ','
            "$trace" edit edits.json "$i" > changed
            case "$i" in
                7|8) op=changed-mark
                    if [ "$i" = 8 ]; then op=changed-seal; fi
                    "$trace" "$op" selected changed > packet
                    control 'invalid checked caller or replay plan' "$calls" rows packet ;;
                *) control 'invalid field backpatch trace' "$trace" observe metadata changed catalog ;;
            esac
        done
        printf ']'
    } > outcomes
    "$paths" rejected outcomes > labels
    receipt=$(mktemp "$out/.mutations.XXXXXX")
    "$trace" labels labels > "$receipt"
    mv "$receipt" "$out/mutations.json"
    receipt=''
    "$trace" effects edits.json
    exit 0
fi
if [ "$mode" = progress ]; then
    "$trace" progress selected linkage.json catalog library "$here/field_paths/partition.lean.inc" > packet
    "$paths" progress packet body "$here/field_paths/walk.lean.inc" > result
    cp "$native/Flow.lean" "$out/Flow.lean"
    cp "$here/ControlBounds.lean.inc" "$out/ControlBounds.lean"
    "$trace" source result > "$out/FieldProgress.lean"
    cd "$here/../../lean"
    export LEAN_PATH="$out"
    for module in Flow ControlBounds FieldProgress; do
        lean -DwarningAsError=true -R "$out" -o "$out/$module.olean" "$out/$module.lean"
        leanchecker "$module"
    done
    receipt=$(mktemp "$out/.field-progress.XXXXXX")
    "$trace" report "$tmp/result" "$out/FieldProgress.lean" > "$receipt"
    mv "$receipt" "$out/field-progress.json"
else
    "$trace" packet selected > wrapper-packet
    "$calls" rows wrapper-packet > rows.json
    "$trace" wrapper selected > wrapper.bin
    "$trace" encoder selected linkage.json catalog library rows.json > packet
    "$paths" compose packet body "$payload/field-progress.json" "$payload/FieldProgress.lean" \
        wrapper.bin "$here/field_paths/writer.lean.inc" > result
    "$trace" total result > "$out/FieldTotal.lean"
    { echo 'import ControlBounds'; cat "$here/acyclic_progress.lean.inc"; } > "$out/Acyclic.lean"
    "$trace" source result > "$out/FieldWriter.lean"
    cd "$here/../../lean"
    export LEAN_PATH="$out:$payload"
    for module in FieldTotal Acyclic FieldWriter; do
        log=$out/$module-axioms.log
        lean -j1 -DwarningAsError=true -R "$out" -o "$out/$module.olean" "$out/$module.lean" > "$log" ||
            { cat "$log" >&2; exit 1; }
        if grep -E 'sorryAx|Lean.ofReduceBool' "$log" >&2; then exit 1; fi
        leanchecker "$module"
    done
    receipt=$(mktemp "$out/.field-wrapper.XXXXXX")
    "$trace" report "$tmp/result" "$out/FieldWriter.lean" "$out/FieldTotal.lean" > "$receipt"
    mv "$receipt" "$out/field-wrapper.json"
fi
receipt=''
"$trace" summary "$tmp/result"
