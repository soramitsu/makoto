#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/reservation_host.sh"
usage() {
    echo 'usage: bash reservation_replay.sh --observed DIR (--tests | --output NEW [--fresh DIR] [--controls])'
}
bad() { usage >&2; exit 2; }
observed='' fresh='' output='' controls=0 tests=0
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --tests) tests=1; shift; continue ;;
        --controls) controls=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --observed) observed=$2 ;;
        --fresh) fresh=$2 ;;
        --output) output=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $observed ]] || bad
if ((tests)); then
    [[ ! $fresh && ! $output && $controls == 0 ]] || bad
else
    [[ $output ]] || bad
    [[ ! -e $output && ! -L $output ]] || { echo 'Choose a fresh output file' >&2; exit 1; }
fi
reservation_init
load_reservation "$observed" "$work/first"
if (( tests )); then
    "$RESERVATION_WORDS" tests "$work/first/image"
    exit
fi
cp "$observed/allocation.json" "$work/allocation"
other=$work/empty
if [[ $fresh ]]; then
    [[ ! $observed/project -ef $fresh/project ]] || { echo 'Expected a separate relink' >&2; exit 1; }
    load_reservation "$fresh" "$work/second"
    cmp "$work/first/image" "$work/second/image" >&2
    cmp "$work/allocation" "$fresh/allocation.json" >&2
    other=$work/second/project
fi
edits=$work/empty
if ((controls)); then edits=$here/reservation_words/changes.json; fi
"$RESERVATION_WORDS" replay "$work/first/image" "$work/allocation" "$work/first/project" "$other" "$edits" >"$work/report"
"$RESERVATION_WORDS" summary "$work/report" >"$work/summary"
(set -C; cat "$work/report" >"$output")
cat "$work/summary"
