#!/bin/sh
# Rebuild the prerequisite projection first. Lean must see only modules
# produced by this run. All image inspection and report checks run locally.
set -eu
usage() {
    echo 'usage: linked_verify.sh --machine DIR --archive DIR --image FILE --output DIR --lean-bin DIR [--leading | --collected]'
}
invalid() { usage >&2; exit 2; }
machine='' archive='' image='' output='' tools='' variant=''
while test "$#" -gt 0; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --leading|--collected)
            test -z "$variant" || invalid
            variant=$1; shift; continue ;;
        --machine|--archive|--image|--output|--lean-bin)
            test "$#" -gt 1 || invalid
            flag=$1 value=$2; shift 2 ;;
        --machine=*|--archive=*|--image=*|--output=*|--lean-bin=*)
            flag=${1%%=*} value=${1#*=}; shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $flag in
        --machine) machine=$value ;;
        --archive) archive=$value ;;
        --image) image=$value ;;
        --output) output=$value ;;
        --lean-bin) tools=$value ;;
    esac
done
test -n "$machine" && test -n "$archive" && test -n "$image" && test -n "$output" &&
    test -n "$tools" && test -x "$tools/lean" && test -x "$tools/leanchecker" || invalid
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
set -- --machine "$machine" --archive "$archive" --image "$image" --output "$output" --lean-bin "$tools"
if test -n "$variant"; then set -- "$@" "$variant"; fi
sh "$here/residual_verify.sh" "$@" >&2

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
cp "$output/residual.json" "$work/prior"
build() {
    mkdir "$work/$1"
    cp -R "$2/src" "$2/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
projection=${MAKOTO_PROJECTION:-$(build projection "$here/projection")}
reader=${MAKOTO_IMAGE_READER:-$(build image "$here/../image")}
timed=${TIMED_CLOSURE:-$(build timed_closure "$here/timed_closure")}

# Read the linked batch once. The independent caller reader and the
# page projection must both see this same byte snapshot.
"$timed" caller-file "$image" >"$work/image"
printf '%s' '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/keys"
"$reader" code "$work/image" "$work/keys" >"$work/function"
"$projection" linked-packet "$work/image" >"$work/packet"
project() {
    cmp "$work/prior" "$output/residual.json"
    "$timed" caller-source "$work/packet" "$here" >"$work/reader"
    "$projection" "$1" "$work/function" "$work/image" "$work/reader" "$here" "$output" "$work/version"
}
export LEAN_PATH="$output" PATH="$tools:$PATH"
"$tools/lean" --version >"$work/version"
project linked-stage >"$work/jobs"
(
    cd "$output"
    run_group() {
        "$tools/lean" --version >"$work/version.$1"
        cmp "$work/version" "$work/version.$1"
        while read -r index name; do
            if test "$index" = "$1"; then
                echo "Checking $name.lean" >&2
                {
                    "$tools/lean" -j1 -s65536 -o "$name.olean" "$name.lean" </dev/null
                    "$tools/leanchecker" "$name" </dev/null
                } >"$name.log" 2>&1
            fi
        done <"$work/jobs"
    }
    workers=''
    for group in 0 1 2 3; do
        run_group "$group" &
        workers="$workers $!"
    done
    failed=0
    for worker in $workers; do wait "$worker" || failed=1; done
    test "$failed" = 0
    run_group 4
)
"$tools/lean" --version >"$work/after"
cmp "$work/version" "$work/after"
project linked-report
