#!/bin/sh
# Check all eight UTF-8 lanes of a Core word. The independent interpreter
# observes the packed block before the native renderer adds its predicates.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: utf8_core.sh CORE [--output DIRECTORY]'; }
bad() { usage >&2; exit 2; }
core='' out=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --output) [ "$#" -ge 2 ] && [ -n "$2" ] || bad; out=$2; shift ;;
        --output=?*) out=${1#*=} ;;
        -*|'') bad ;;
        *) [ -z "$core" ] || bad; core=$1 ;;
    esac
    shift
done
[ -n "$core" ] || bad
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/utf8-core.XXXXXXXX")
# Bash 3.2, the macOS sh, leaves an unset variable or a syntax error with
# status 0 once an EXIT trap is set. Every run that stops early has status 1.
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
paths=${MAKOTO_UTF8_PATHS:-$(literal_build release/utf8_paths)}
observer=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(literal_build rup_check)}
export MAKOTO_RUP_CHECK
cp -- "$core" "$work/core"
jq empty "$work/core"
if [ -z "$out" ]; then out=$work/proof; fi
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
"$observer" block "$work/core" >"$work/block"
"$paths" lanes "$work/block" "$native/core_axioms.lean.inc" >"$out/Utf8SourceBlock.lean"
# An empty module would compile.
[ -s "$out/Utf8SourceBlock.lean" ] || { echo 'empty UTF-8 lane proof' >&2; exit 1; }
(cd "$formal" && lake build --wfail Makoto.Utf8Pairs)
library=$(CDPATH='' cd -- "$formal" && pwd -P)/.lake/build/lib/lean
mkdir -p "$out/audit/Norito"
(
    cd "$formal"
    export LEAN_PATH="$out:$library"
    lean -DwarningAsError=true -o "$out/audit/Norito/Utf8Machine.olean" audit/Norito/Utf8Machine.lean
    leanchecker audit.Norito.Utf8Machine
)
literal_lean "$out" Utf8SourceBlock '' "$library"
echo "Lean and independent LRAT replay verified the Core SWAR block for all input word pairs \
whose preceding byte is at most F4, including all reachable accepted prefixes."
finished=yes
