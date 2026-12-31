#!/usr/bin/env bash
# The reader against one-line changes of the production source. Each row of
# changes.json must be refused, or must change the model that it is lifted
# into. A changed comment or layout must change nothing.
set -euo pipefail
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
count() { grep -c "^$1 (" "$work/controls"; }
echo "Refused $(count refused) changes of the production source, lifted $(count lifted) into a changed model and ignored $(count same) in comments and layout."
