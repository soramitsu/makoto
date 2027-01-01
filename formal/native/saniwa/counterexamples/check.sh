#!/usr/bin/env bash
# Apply the Makoto mutation plan, regenerate the claims and replay the module.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")/.." && pwd -P)
# shellcheck source=../readers.sh
source "$here/readers.sh"
usage() {
    echo 'usage: verify.sh --controls {guards|entry|widths|tails|padding|crc-step} IMAGE CORE OUT [--receipt FILE]' >&2
    exit 2
}
case ${1-} in guards|entry|widths|tails|padding|crc-step) ;; *) usage ;; esac
case $# in
    4) receipt= ;;
    5) [[ $5 = --receipt=?* ]] || usage; receipt=${5#*=} ;;
    6) [[ $5 = --receipt && -n $6 ]] || usage; receipt=$6 ;;
    *) usage ;;
esac
if [[ -n $receipt && $receipt != /* ]]; then receipt=$PWD/$receipt; fi
family=$1
work=$(mktemp -d)
pending=
cleanup() {
    if [[ -n $pending ]]; then rm -f "$pending"; fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
mkdir -p "$4"
out=$(cd "$4" && pwd -P)
mkdir -p "$work/job/out"
cp "$2" "$work/job/image"
cp "$3" "$work/job/core"
cp "$here/counterexamples/$family.json" "$work/job/cases"
cd "$work/job"
driver=${MAKOTO_COUNTEREXAMPLES:-$(build_reader saniwa/counterexamples)}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(build_reader image)}
MAKOTO_NATIVE_ENTRIES=${MAKOTO_NATIVE_ENTRIES:-$(build_reader saniwa/native_entries)}
export MAKOTO_IMAGE_READER MAKOTO_NATIVE_ENTRIES
"$MAKOTO_IMAGE_READER" ranges image core >./ranges
case $family in entry|widths|crc-step)
    MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(build_reader core_observer)}
    export MAKOTO_CORE_OBSERVER ;;
esac
case $family in
    guards) bash "$here/goals.sh" guard-controls image core >guards ;;
    widths|crc-step)
        MAKOTO_PORTABLE_GOALS=${MAKOTO_PORTABLE_GOALS:-$(build_reader portable_goals)}
        export MAKOTO_PORTABLE_GOALS
        if [[ $family = widths ]]; then
            MAKOTO_LENGTH_LOOPS=${MAKOTO_LENGTH_LOOPS:-$(build_reader length_loops)}
            export MAKOTO_LENGTH_LOOPS
            sh "$here/length_loop.sh" image core >loops
        fi ;;
    padding)
        MAKOTO_PADDING_EFFECTS=${MAKOTO_PADDING_EFFECTS:-$(build_reader padding_effects)}
        MAKOTO_PADDING_GOALS=${MAKOTO_PADDING_GOALS:-$(build_reader padding_goals)}
        export MAKOTO_PADDING_EFFECTS MAKOTO_PADDING_GOALS
        "$MAKOTO_IMAGE_READER" linkage image >links ;;
    tails)
        MAKOTO_TAIL_GOALS=${MAKOTO_TAIL_GOALS:-$(build_reader tail_goals)}
        export MAKOTO_TAIL_GOALS ;;
esac
"$driver" prepare cases "$family" >./plan
{
    read -r module report
    while read -r action label candidate; do
        case $action in
            abi)
                if sh "$here/tail_goals.sh" image "$candidate" >refused 2>"$label.reason"; then
                    echo "accepted unsupported tail ABI $label" >&2
                    exit 1
                fi ;;
            terms)
                sh "$here/../core_observe.sh" terms "$candidate" core "$label.ids" >"$label.goal" ;;
            loop) sh "$here/length_loop.sh" "$candidate" core >"$label.goal" ;;
            image) bash "$here/goals.sh" "$family" "$candidate" core >"$label.goal" ;;
            source) bash "$here/goals.sh" "$family" image "$candidate" >"$label.goal" ;;
            *) exit 1 ;;
        esac
    done
} <plan
"$driver" proof cases >"out/$module.lean"
sh "$here/../release/guard_observer/compile.sh" "out/$module.lean" out "$work/job/out"
"$driver" receipt cases >result
cp out/* "$out/"
publish() {
    [[ ! -d $1 ]] || exit 1
    pending=$(mktemp "$(dirname "$1")/.receipt.XXXXXXXX")
    cat result >"$pending"
    mv -f "$pending" "$1"
    pending=
}
if [[ -n $report ]]; then publish "$out/$report"; fi
if [[ -n $receipt ]]; then publish "$receipt"; else "$driver" display cases; fi
