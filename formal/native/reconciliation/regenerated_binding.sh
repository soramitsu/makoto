#!/bin/sh
# Bind the generated helper bodies of a fresh model to the archived C
# translation unit. Without --model compare the archive with itself.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: regenerated_binding.sh --archive FILE --old-base FILE --new-base FILE'
    echo '                              [--model FILE] [--controls]'
}
archive='' old='' new='' model='' controls=''
while [ "$#" -gt 0 ]; do
    case $1 in
    --help|-h) usage; exit 0 ;;
    --controls) controls=1; shift; continue ;;
    --*=*) name=${1%%=*} value=${1#*=}; shift ;;
    --*) name=$1; [ "$#" -gt 1 ] || { usage >&2; exit 2; }; value=$2; shift 2 ;;
    *) usage >&2; exit 2 ;;
    esac
    case $name in
    --archive) archive=$value ;;
    --old-base) old=$value ;;
    --new-base) new=$value ;;
    --model) model=$value ;;
    *) usage >&2; exit 2 ;;
    esac
done
if [ -z "$archive" ] || [ -z "$old" ] || [ -z "$new" ]; then usage >&2; exit 2; fi
. "$here/proof_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
# proof_call refuses an empty answer.
proof_call "$work/locations" helper_bindings locations "$archive" "$old" "$new"
proof_call "$work/qualified" helper_bindings qualify "$archive" "${model:-$archive}"
if [ -n "$controls" ]; then
    proof_call "$work/controls" helper_bindings controls "$archive"
else
    echo null >"$work/controls"
fi
jq -S --slurpfile locations "$work/locations" --slurpfile controls "$work/controls" \
    '.location_offsets = $locations[0] | if $controls[0] then .controls = $controls[0] else . end' "$work/qualified"
finished=yes
