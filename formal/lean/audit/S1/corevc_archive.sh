#!/bin/sh
# Replay the four direct tables or the prepared Copy receipts from source.
set -eu
set -f
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
pkg=$root/formal/native/s1_archive
package=$root/formal/native/s1_package
fail() { echo "$*" >&2; exit 2; }
bundle='' report='' tree='' scope=direct jobs=2 inventory=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help)
            echo 'Usage: sh corevc_archive.sh --bundle PATH [--jobs 1..8] [--copy] [--report NEW]'
            echo '       [--tree DIRECTORY] [--inventory]'
            echo 'Use --inventory for source hashes only, without checking proofs.'
            exit 0;;
        --copy) scope=copy; shift; continue;;
        --inventory) inventory=yes; shift; continue;;
    esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --bundle) bundle=$2;;
        --report) report=$2;;
        --jobs) jobs=$2;;
        --tree) tree=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
[ -n "$bundle" ] || fail '--bundle is required'
case "$jobs" in [1-8]) ;; *) fail 'expected 1 to 8 jobs';; esac
bundle=$(CDPATH='' cd -- "$bundle" && pwd -P)
if [ "$inventory" = no ]; then
    version=$(sed 's/.*:v//' "$root/formal/lean/lean-toolchain")
    case "$(lean --version)" in "Lean (version $version,"*) ;; *) fail "expected Lean $version";; esac
fi
job=$(mktemp -d)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
job=$(CDPATH='' cd -- "$job" && pwd -P)
if [ -z "$tree" ]; then tree=$job/output; fi
mkdir -p "$tree"
tree=$(CDPATH='' cd -- "$tree" && pwd -P)
# Refuse pre-existing module directories, including symlinks and old objects.
mkdir "$tree/shared"
build() { sh "$here/service_build.sh" "$1" "$job"; }
if [ -z "${S1_ARCHIVE:-}" ]; then S1_ARCHIVE=$(build s1_archive); fi
tables='minimum distance loop rec'
if [ "$scope" = copy ]; then tables=copy; fi
names() (
    set +f
    for file in "$1"/*.lean "$1"/.*.lean "$1"/.lean; do
        if [ ! -e "$file" ] && [ ! -L "$file" ]; then continue; fi
        [ -f "$file" ] && [ ! -L "$file" ] || fail "invalid input $file"
        printf '%s\000' "${file##*/}"
    done
)
for table in $tables; do
    dir=$job/$table
    mkdir "$dir" "$tree/$table" "$dir/tree"
    folder=$bundle/s1/$table
    if [ "$scope" = copy ]; then folder=$bundle/native/audit; fi
    names "$folder" >"$dir/names"
    "$S1_ARCHIVE" accept "$table" "$dir" "$here" "$folder" >"$dir/roots" ||
        fail "changed or invalid archived sources for $table"
done
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(build s1_calls); fi
if [ -z "${S1_PACKAGE:-}" ]; then S1_PACKAGE=$(build s1_package); fi
sh "$package/sources.sh" --basis >"$job/shared"
while IFS= read -r name; do
    printf '%s\000' "$name"
    cat "$root/formal/lean/$(printf %s "$name" | tr . /).lean"
    printf '\000'
done <"$pkg/shared" >>"$job/shared"
for table in $tables; do
    dir=$job/$table
    cat "$job/shared" >>"$dir/known"
    if [ "$table" = distance ]; then
        if [ -z "${S1_RENDER_DRIVER:-}" ]; then
            mkdir "$job/render"
            sh "$here/render/build.sh" "$job/render"
            S1_RENDER_DRIVER=$job/render/target/debug/s1_render
        fi
        "$S1_ARCHIVE" distance "$here/render/templates/direct/Distance.lean.in" >"$dir/packet"
        {
            printf 'CoreVCNativeDistance\000'
            "$S1_RENDER_DRIVER" --direct "$dir/packet" "$here/CoreVCCallExample.lean"
            printf '\000'
        } >>"$dir/known"
    fi
    "$S1_CALLS" sources "$(cat "$dir/roots")" "$dir/known" "$here" >"$dir/sources"
    "$S1_PACKAGE" stage "$dir/sources" "$dir/tree" >"$dir/layers"
    "$S1_PACKAGE" affected "$dir/sources" "$dir/seeds" >"$dir/scoped"
done
"$S1_ARCHIVE" prepare "$scope" "$job" "$tree" >"$job/inventory"
output=$job/inventory
if [ "$inventory" = no ]; then
    sh "$pkg/build.sh" "$tree" "$jobs" "$job/layers"
    output=$job/report
    "$S1_ARCHIVE" report "$scope" "$job" "$tree" >"$output"
    label='four direct receipt tables'
    if [ "$scope" = copy ]; then label='both Copy field receipts'; fi
    echo "Checked $(wc -w <"$job/layers" | tr -d ' ') modules from source for $label."
elif [ -z "$report" ]; then
    cat "$output"
fi
if [ -n "$report" ]; then "$S1_ARCHIVE" publish "$output" "$report"; fi
