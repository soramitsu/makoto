#!/usr/bin/env bash
# Keep the delivered bytes and LF schedule fixed while altering one operation.
set -euo pipefail
if (( $# )); then echo "Usage: $0" >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/refusal-controls.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
source "$here/first_refusal/tools.sh"
FIRST_REFUSAL=${FIRST_REFUSAL:-$(build_tool first_refusal)}
"$FIRST_REFUSAL" controls "$here/first_refusal/transfer.txt"
cd "$work"
printf '1\n1 1 1 0 1 0\n' > cmd
"$FIRST_REFUSAL" fixture "$here/first_refusal/writes.txt" > original
for mode in plain reverse; do
    "$FIRST_REFUSAL" "$mode" "$cases" cmd R A > requests
    "$SUBMISSION_PLAN" expand requests > "$mode"
done
readback() {
    "$SUBMISSION_TRACE" check "$1" A empty R T empty journal >/dev/null
}
reject() {
    local status=0
    readback "$2"
    "$FIRST_REFUSAL" compare "$1" "$2" >out 2>err || status=$?
    [[ $status == 1 && ! -s out ]] || exit 1
    printf 'wrong first-refusal stdio calls\n' | cmp - err
}
readback original
[[ $("$FIRST_REFUSAL" compare plain original) == 51 ]] || exit 1
reject reverse original
for i in {0..125}; do reject plain "$i.bin"; done
echo 'first-refusal synthetic stdio check 51 snapshot calls, 127 edits rejected'
