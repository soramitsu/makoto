#!/usr/bin/env bash
# Keep native and Saniwa acceptance separate. A source comparison requires
# both verifier processes, and each event must identify its exact archive.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: cross_profile.sh --package PATH --native VERIFIER OFUDA --reference VERIFIER OFUDA [--selector-report FILE] [--mutations]'
}
invalid() { usage >&2; exit 2; }
package=
native=
reference=
first=
second=
report=
tests=plain
output=plain
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --mutations) tests=controls; shift; continue ;;
        --native|--reference)
            (( $# >= 3 )) || invalid
            [[ -x $2 && -f $2 && -f $3 ]] || invalid
            if [[ $1 == --native ]]; then
                first=$(realpath "$2")
                native=$(realpath "$3")
            else
                second=$(realpath "$2")
                reference=$(realpath "$3")
            fi
            shift 3
            continue
            ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in
        --package) package=$value ;;
        --selector-report) report=$value; output=selectors ;;
        *) invalid ;;
    esac
    shift
done
[[ -d $package && -f $native && -f $reference && ! -d $report ]] || invalid
package=$(CDPATH='' cd "$package" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-paired.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${PAIRED_SOURCES:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    PAIRED_SOURCES=$work/target/debug/paired_sources
fi
if [[ $output == selectors ]]; then
    "$PAIRED_SOURCES" sample "$work" "$first" "$second"
fi
replay() {
    local name=$1 verifier=$2 archive=$3 artifact=$4 help_text flag=
    cp "$archive" "$work/$name.ofuda"
    help_text=$("$verifier" --help 2>&1)
    if [[ $help_text =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then flag=--unreviewed; fi
    if ! KAMOTSU_EVIDENCE_CACHE=off "$verifier" --message-format json --package "$package" verify \
        ${flag:+"$flag"} "$archive" "$artifact" > "$work/$name.events"; then
        tail -c 2000 "$work/$name.events" >&2
        exit 1
    fi
    cmp "$archive" "$work/$name.ofuda"
}
a=$native
b=$reference
case ${a##*/} in *.*) a=${a%.*} ;; esac
case ${b##*/} in *.*) b=${b%.*} ;; esac
replay native "$first" "$native" "$a"
replay lean "$second" "$reference" "$b"
"$PAIRED_SOURCES" compare "$work" "$first" "$second" "$a.evidence" "$b.evidence" "$tests" "$output" > "$work/summary"
if [[ $output == selectors ]]; then
    temporary=$(mktemp "$report.XXXXXXXX")
    cp "$work/selectors.json" "$temporary"
    mv "$temporary" "$report"
fi
cat "$work/summary"
