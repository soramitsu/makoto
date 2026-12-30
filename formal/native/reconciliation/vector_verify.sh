#!/bin/sh
# Keep proof inputs in a fresh directory. The measured programs and
# archived certificates are data throughout this qualification. A complete
# run needs UNICORN_SDK and SLEIGH_ENGINE, as described in grouped_observe.sh.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    echo 'usage: vector_verify.sh --evidence DIR --output DIR --sail DIR --proofs DIR --lean-bin DIR'
    echo '       vector_verify.sh --evidence DIR --source-only|--sources-only'
}
invalid() { usage >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
evidence='' output='' sail='' proofs='' tools='' mode=all
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --source-only|--sources-only) test "$mode" = all || invalid; mode=$1; shift; continue ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -gt 1 || invalid; opt=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $value in /*) path=$value ;; *) path=$PWD/$value ;; esac
    case $opt in
        --evidence) evidence=$path ;;
        --output) output=$path ;;
        --sail) sail=$path ;;
        --proofs) proofs=$path ;;
        --lean-bin) tools=$path ;;
        *) invalid ;;
    esac
done
test -n "$evidence" || invalid
if test "$mode" = all; then
    test -n "$output" && test -n "$proofs" && test -n "$sail" && test -n "$tools" || invalid
    mkdir "$output"
    output=$(CDPATH='' cd -- "$output" && pwd)
else
    test -z "$output$proofs$sail$tools" || invalid
fi

work=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
build() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2 || return 1
    echo "$work/$1/target/debug/$1"
}
observe() {
    sh "$here/grouped_observe.sh" "$@" >&2
}

project=${MAKOTO_GROUPED_PROJECT:-$(build grouped_project)}
if test "$mode" != --sources-only; then
    observe kernel "$evidence" "$work"
    "$project" source "$evidence" "$work/original" "$work/kernel" >"$work/source"
    if test "$mode" = --source-only; then cat "$work/source"; finished=yes; exit 0; fi
fi

prints=$here/grouped_project/prints.json
catalog=$here/study_reports/plan.json
"$project" core "$evidence/niuepay-machine/collected/package/target/release/niue_fee_reconciliation" >"$work/core"
rows=${MAKOTO_DELTA_ROWS:-$(build delta_rows)}
"$rows" checked-release "$work/core" "$here/delta_rows/program.json" \
    "$here/DeltaChecked.lean.in" "$here/GroupedCore.lean.in" >"$work/checked"
observe regions "$evidence" "$work"
reports=${MAKOTO_GROUPED_REPORTS:-$(build grouped_reports)}
for i in 0 1 2 3; do
    "$reports" helper "$work/batch$i" "$work/scalar$i" >"$work/helper$i"
done
"$project" project "$here" "$prints" "$catalog" "$work/checked" "$work/images" \
    "$work/helper0" "$work/helper1" "$work/helper2" "$work/helper3" >"$work/projected"
if test "$mode" = --sources-only; then cat "$work/projected"; finished=yes; exit 0; fi

projection=${MAKOTO_PROJECTION:-$(build projection)}
mkdir "$output/lean"
"$projection" proof-stage "$work/projected" "$output/lean" >"$work/modules"
(
    cd "$output/lean"
    export LEAN_PATH="$output/lean" PATH="$tools:$PATH"
    "$tools/lean" --version >"$work/version"
    while IFS= read -r name; do
        echo "Checking $name.lean" >&2
        {
            "$tools/lean" -j1 -s65536 -o "$name.olean" "$name.lean" </dev/null
            "$tools/leanchecker" "$name" </dev/null
        } >"$name.log" 2>&1
    done <"$work/modules"
)
"$projection" proof-check "$work/projected" "$prints" "$output/lean" >"$work/proved"
"$project" lean "$work/version" "$work/proved" "$prints" >"$work/lean"
"$project" archive "$work/lean" >"$output/lean.json"

for kind in chain slices; do
    dir=$work/$kind
    mkdir "$dir"
    "$project" requests "$kind" >"$dir/requests"
    observe "$kind" "$evidence" "$dir" "$sail" "$proofs"
    for i in 0 1; do
        "$project" link "$catalog" "$dir/link$i" "$dir/image$i" "$dir/batch$i" "$dir/scalar$i" >"$dir/checked$i"
    done
    "$project" bind "$dir/reports" "$dir/checked0" "$dir/checked1" >"$dir/archive"
    "$reports" "$kind" "$dir/archive" >"$dir/result"
    "$project" archive "$dir/archive" >"$output/$kind.json"
done
"$project" summary "$work/source" "$work/lean" "$work/chain/result" "$work/slices/result" >"$work/result"
"$project" archive "$work/result" >"$output/summary.json"
"$project" display "$work/result"
finished=yes
