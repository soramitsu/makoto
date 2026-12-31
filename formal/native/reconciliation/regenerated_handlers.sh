#!/bin/sh
# Repeat the symbolic readers of the instruction handlers on one C model
# and compare every generated Lean module with the replayed sources.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: regenerated_handlers.sh --bundle DIR --new DIR --model FILE --out NEW_FILE [--old]'; }
for arg do
    case $arg in --help|-h) usage; exit 0 ;; esac
done
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
. "$here/regenerated_host.sh"
. "$here/handler_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
proof_reader sail_handlers
if ! "$reader" options "$@" >"$work/options" 2>/dev/null; then usage >&2; exit 2; fi
[ -s "$work/options" ] || proof_die 'no answer from sail_handlers'
get() { jq -r --arg key "$1" '.[$key] // empty' "$work/options"; }
out=$(get out)
if [ -e "$out" ] || [ -L "$out" ]; then echo 'choose a fresh report path' >&2; exit 2; fi
: >"$work/cells"
pin=$projection_model dialect=1
old=$(get old)
if [ -n "$old" ]; then pin=$projection_snapshot dialect=0; fi
bundle=$(get bundle)
new=$(get new)
model=$(get model)
projection_handlers "$bundle" "$new" "$model" "$pin" "$dialect" "$work/report"
identity=$(probe_digest "$work/report")
set -C
cat "$work/report" >"$out"
set +C
echo "$identity"
finished=yes
