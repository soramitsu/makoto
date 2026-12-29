#!/bin/sh
# Regenerate the slice copy proof from the linked routine and checked Core.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: text_copy.sh --image IMAGE --core CORE [--mutations | --payload] [--output DIR]'
}
bad() { usage >&2; exit 2; }
image='' core='' output='' mode=text mutations=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image) [ "$#" -ge 2 ] || bad; image=$2; shift ;;
        --core) [ "$#" -ge 2 ] || bad; core=$2; shift ;;
        --output) [ "$#" -ge 2 ] || bad; output=$2; shift ;;
        --payload) mode=payload ;;
        --mutations) mutations=yes ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] || bad
if [ "$mode" = payload ] && [ "$mutations" = yes ]; then bad; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -- "$image" "$tmp/library"
cp -- "$core" "$tmp/core"
if [ -z "$output" ]; then output=$tmp/output; fi
mkdir -p -- "$output"
out=$(CDPATH='' cd -- "$output" && pwd)
build() {
    mkdir "$tmp/$1"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$1/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$1" build >&2
    echo "$tmp/$1/target/debug/$1"
}
reader=${MAKOTO_IMAGE_READER:-$(build image)}
copy=${MAKOTO_TEXT_COPY:-$(build text_copy)}
if [ "$mode" = payload ]; then loop=${MAKOTO_COPY_LOOP:-$(build copy_loop)}; fi
if [ "$mutations" = yes ]; then
    edits=${MAKOTO_IMAGE_CONTROLS:-$(build image_controls)}
    flow=${MAKOTO_LINKED_FLOW:-$(build linked_flow)}
fi
compile() (
    cd "$here/../lean"
    export LEAN_PATH="$1:$PWD/.lake/build/lib/lean"
    lean -DwarningAsError=true -R "$2" -o "$1/$3.olean" "$2/$3.lean"
)
replay() (
    cd "$here/../lean"
    export LEAN_PATH="$1:$PWD/.lake/build/lib/lean"
    leanchecker CopyCandidate
)
cd "$tmp"
"$reader" ranges library core > ranges.json
"$reader" linkage library > linkage.json
if [ "$mode" = payload ]; then
    "$copy" function core > function.json
    "$loop" function.json > checked
    grep -qx ok checked
fi
"$copy" "$mode" core ranges.json library linkage.json > packet
tail -n +2 packet > "$out/CopyCandidate.lean"
compile "$out" "$here" TextCopy
compile "$out" "$out" CopyCandidate
replay "$out"
if [ "$mutations" = no ]; then head -n 1 packet; exit 0; fi

# Check each negative against the same layer as the original run. A
# missing command, an unexpected diagnostic or a failed leanchecker
# invocation does not count as rejection of an instruction edit.
reject() {
    expected=$1
    shift
    if "$@" > result 2> diagnostic; then
        echo "accepted mutation $label" >&2
        exit 1
    else
        status=$?
        if [ "$status" != 1 ] || [ -s result ] || ! grep -Fxq "$expected" diagnostic; then
            cat diagnostic >&2
            exit 1
        fi
    fi
}
"$reader" index library > layout
"$copy" metadata core ranges.json library layout > meta
: > labels
for i in 0 1 2 3 4 5 6 7; do
    "$edits" linkage meta library "$i" > changed
    head -n 1 changed > control
    tail -n +2 changed > candidate
    "$copy" describe control > descriptor
    check=$(sed -n '1p' descriptor)
    label=$(sed -n '2p' descriptor)
    if [ "$check" = entries ]; then
        error='invalid or unsupported Mach-O image, export or Core entry table'
        if [ "$i" = 2 ]; then error='expected a linked arm64 executable or dylib'; fi
        reject "$error" "$reader" ranges candidate core
    else
        "$reader" index candidate > linked
        "$reader" linkage candidate > stubs
        "$reader" ranges candidate core > table
        if [ "$check" = flow ]; then
            "$copy" flow control linked stubs table candidate > request
            head -n 1 request > environment
            tail -n +2 request > body
            reject 'invalid linked stack annotation' "$flow" one environment body
        elif [ "$check" = copy ]; then
            if "$copy" text core table candidate stubs > replacement 2> diagnostic; then
                stage=$tmp/changed-$i
                mkdir "$stage"
                cp "$out/TextCopy.olean" "$stage/"
                tail -n +2 replacement > "$stage/CopyCandidate.lean"
                if compile "$stage" "$stage" CopyCandidate > proof.log 2>&1; then
                    replay "$stage"
                    echo "accepted mutation $label" >&2
                    exit 1
                else
                    status=$?
                    if [ "$status" != 1 ] || ! grep -Fq 'CopyCandidate.lean:' proof.log; then
                        cat proof.log >&2
                        exit 1
                    fi
                    cat proof.log
                fi
            else
                status=$?
                if [ "$status" != 1 ] || [ -s replacement ] || ! grep -Fxq 'invalid slice copy path' diagnostic; then
                    cat diagnostic >&2
                    exit 1
                fi
            fi
        else
            exit 1
        fi
    fi
    echo "Rejected $label" >> labels
done
cat labels
