#!/bin/sh
# The timed links stay data throughout. Inspect and compare the checked
# snapshots, then validate the signed pages. Re-index every changed copy.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: vector_control.sh --kind chain|slices --controls ARCHIVES'
    echo '       vector_control.sh --kind chain|slices --before FILE --after FILE'
}
invalid() { usage >&2; exit 2; }
archives='' kind='' before='' after=''
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; opt=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $opt in
        --kind) kind=$value ;;
        --controls) archives=$value ;;
        --before) before=$value ;;
        --after) after=$value ;;
        *) invalid ;;
    esac
done
case $kind in chain|slices) ;; *) invalid ;; esac
if test -n "$archives"; then
    test -z "$before$after" || invalid
    before=$archives/niuepay-collected/$kind/measure
    after=$archives/niuepay-vector/$kind/measure
fi
test -n "$before" && test -n "$after" || invalid
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$2/src" "$2/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
fields=${IMAGE_FIELDS:-$(tool image_fields "$here/image_fields")}
"$fields" baseline "$here/image_fields/links.sha256" "$kind" "$before" >"$work/before"
"$fields" timing "$after" >"$work/after"
image=${IMAGE:-$(tool image "$here/../image")}
check=${VECTOR_CHECKS:-$(tool vector_checks "$here/vector_checks")}
"$image" timing "$work/before" >"$work/left"
left_size=$("$image" text-size "$work/before")
compare() {
    "$image" timing "$1" >"$2" || return 1
    "$check" compare "$kind" "$work/before" "$work/left" "$1" "$2" >"$3" || return 1
    "$fields" grouped "$left_size" "$work/before" >/dev/null || return 1
    right_size=$("$image" text-size "$1") || return 1
    "$fields" grouped "$right_size" "$1" >/dev/null || return 1
}
compare "$work/after" "$work/right" "$work/report"
if test -z "$archives"; then
    cat "$work/report"
    exit 0
fi
"$check" edits "$work/after" "$work/right" >"$work/plan"
: >"$work/errors"
i=0
while test "$i" -lt 11; do
    "$check" mutate "$work/after" "$work/plan" "$i" >"$work/changed"
    if compare "$work/changed" "$work/changed-index" "$work/changed-report" 2>>"$work/errors"; then
        echo "accepted Rust edit $i" >&2
        exit 1
    fi
    i=$((i+1))
done
"$check" observed "$work/report" "$work/plan" "$work/errors"
