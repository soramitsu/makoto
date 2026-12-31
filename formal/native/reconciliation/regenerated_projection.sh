#!/bin/sh
# Read the matching Arm Sail and C revisions and rebind the branch programs.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: regenerated_projection.sh --old DIR --new DIR --snapshot FILE --model FILE'
    echo '         --library DIR --bundle DIR --step-inputs DIR --out NEW_DIR [--complete]'
}
refuse() { usage >&2; echo "regenerated_projection.sh: error: $1" >&2; exit 2; }
old='' new='' snapshot='' model='' library='' bundle='' steps='' out='' complete=''
while [ "$#" -gt 0 ]; do
    case $1 in
    --help|-h) usage; exit 0 ;;
    --complete) complete=1; shift; continue ;;
    --*=*) name=${1%%=*} value=${1#*=}; shift ;;
    --*) [ "$#" -gt 1 ] || refuse "expected a value for $1"; name=$1 value=$2; shift 2 ;;
    *) refuse "unexpected argument $1" ;;
    esac
    case $name in
    --old) old=$value ;;
    --new) new=$value ;;
    --snapshot) snapshot=$value ;;
    --model) model=$value ;;
    --library) library=$value ;;
    --bundle) bundle=$value ;;
    --step-inputs) steps=$value ;;
    --out) out=$value ;;
    *) refuse "unexpected argument $name" ;;
    esac
done
for value in "$old" "$new" "$snapshot" "$model" "$library" "$bundle" "$steps" "$out"; do
    [ -n "$value" ] || refuse 'eight paths are required'
done
if [ -e "$out" ] || [ -L "$out" ]; then refuse 'choose a fresh output folder'; fi
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
. "$here/regenerated_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
# The readers name an Arm tree by its root. Also accept its src directory.
case ${old%/} in */src) old=$(dirname "${old%/}") ;; esac
case ${new%/} in */src) new=$(dirname "${new%/}") ;; esac
projection_extract "$old" "$new" "$snapshot" "$model" "$library" "$bundle" "$steps"
branch_pinned "$work/record" "$projection_report" 'changed projection'
mkdir -- "$out"
cp "$work/record" "$out/observations.json"
text=$(probe_text "$work/compared")
echo "$projection_report $text"
if [ -z "$complete" ]; then finished=yes; exit 0; fi
projection_complete 'changed inventory'
cp "$work/inventory" "$out/inventory.json"
jq -c .totals "$work/tmp/complete" >"$work/tmp/totals"
text=$(probe_text "$work/tmp/totals")
echo "$projection_inventory $text"
finished=yes
