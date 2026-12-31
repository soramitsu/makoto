#!/bin/sh
# Run the current projection readers before publishing any Lean evidence.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: regenerated_replay.sh --bundle DIR --lean-bin DIR --out NEW_DIR'
    echo '       --observations FILE [--jobs 1..20] [--trusted-objects DIR'
    echo '       [--memory-objects DIR] [--branch-objects DIR]]'
}
case ${1:-} in -h|--help) usage; exit 0 ;; esac
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/regenerated_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
if [ -n "${OPERAND_CHECKS:-}" ]; then
    folder=$(CDPATH='' cd -- "$(dirname "$OPERAND_CHECKS")" && pwd -P)
    ln -s "$folder/${OPERAND_CHECKS##*/}" "$work/readers/operand_checks"
fi
proof_reader operand_checks
if ! "$reader" replay-options "$@" >"$work/options"; then usage >&2; exit 2; fi
[ -s "$work/options" ] || proof_die 'no answer from operand_checks'
get() { jq -r --arg key "$1" '.[$key] // empty' "$work/options"; }
out=$(get out)
if [ -e "$out" ] || [ -L "$out" ]; then echo 'choose a new output directory' >&2; exit 2; fi
lean=$(get lean-bin)
version=$("$lean/lean" --version)
case "$version" in 'Lean (version 4.30.0,'*) ;; *) echo 'requires Lean 4.30.0' >&2; exit 1 ;; esac
lean=$(CDPATH='' cd -- "$lean" && pwd -P)
cache=$(get trusted-objects)
trusted=0
if [ -n "$cache" ]; then
    echo 'Trusting 827 source-matched objects.'
    trusted=827
fi
source=$(get observations)
bundle=$(get bundle)
projection_file "$work/observations" "$source" 2097152 "$projection_report"
projection_prior "$bundle"
projection_witnesses "$work/observations" "$work/witnesses"
projection_sources "$work/witnesses" "$work/sources"
if [ -n "$cache" ]; then
    mkdir "$work/warm"
    proof_call "$work/tmp/schedule" operand_checks replay-plan "$here"
    jq -ac '.extra | keys_unsorted' "$work/tmp/schedule" >"$work/tmp/extra-order"
    branch_link "$work/warm" "$work/prior/full" "$cache"
    other=$(get memory-objects)
    branch_link "$work/warm" "$work/prior/memory" "${other:-$cache}"
    other=$(get branch-objects)
    branch_link "$work/warm" "$work/prior/branch" "${other:-$cache}"
    branch_canonical "$work/sources" "$work/files"
    branch_warm "$work/warm" "$work/files" "$work/tmp/extra-order" "$work/logs"
else
    branch_join "$work/entire" "$work/deps" "$work/sources"
    jobs=$(get jobs)
    branch_replay "$work/entire" "$work/cold" "${jobs:-1}" "$work/all"
    branch_ledger "$work/all" 'different branch reports'
    branch_select "$work/all" "$work/sources" "$work/logs"
fi
branch_canonical "$work/logs" "$work/reports"
proof_call "$work/result" operand_checks replay-write "$here" "$out" "$work/observations" "$work/sources" \
    "$work/reports" "$trusted"
jq -r '"Checked \(.extension) extension modules and \(.conclusions) conclusions."' "$work/result"
finished=yes
