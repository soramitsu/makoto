#!/usr/bin/env bash
# The reader against one-line changes of the production source. Each row of
# changes.json must be refused, or must change the model that it is lifted
# into. A changed comment or layout must change nothing. --list names them.
set -euo pipefail
list=0
case "$*" in
    '') ;;
    --list) list=1 ;;
    *) echo "usage: $0 [--list]" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/host-call.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
. "$here/host_call/tools.sh"
host_call_program
"$HOST_CALL" digests "$root" "$here/host_call" > "$work/reviewed"
cmp "$work/reviewed" "$here/host_call/reviewed.txt"
"$HOST_CALL" controls "$root" "$here/host_call" > "$work/controls"
if (( list )); then cat "$work/controls"; fi
count() { grep -c "^$1 (" "$work/controls"; }
echo "Refused $(count 'Extraction refused') changes of the production source, lifted $(count 'Changed model') into a changed model and ignored $(count 'Same model') in comments and layout."
