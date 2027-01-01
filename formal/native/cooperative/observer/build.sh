#!/bin/sh
# Build the observer of the interpreter's scheduler from toolchain/interp.
#   build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
cd "$here/../../../.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/task-observer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# The dispatcher, the end of a task and the state of the random numbers are
# private. These copies open them and change nothing else. `open_line FILE
# LINE` puts pub before the one line that has this text.
open_line() {
    awk -v text="$2" '
        { at = $0; sub(/^ */,"",at) }
        at == text { sub(/[^ ]/,"pub &"); n++ }
        { print }
        END { if (n != 1) exit 1 }' "$tmp/$1" > "$tmp/next" || {
        echo "build.sh: $1 is not in the form that the observer knows: $2" >&2; exit 1; }
    mv "$tmp/next" "$tmp/$1"
}
cp toolchain/interp/int_sched.mkt toolchain/interp/int_exec.mkt "$tmp/"
open_line int_sched.mkt 'random: u64,'
open_line int_exec.mkt 'fn finish_task(x: &mut Exec) uses alloc {'
open_line int_exec.mkt 'fn reschedule(x: &mut Exec, finished: bool) -> bool uses alloc {'

# modules.txt has every module of the observer. The study's reader measures
# the same files.
list=$here/modules.txt
standard=$(sed -n 's|^std/||p' "$list")
modules=$(sed -e '/^std\//d' -e "s|^toolchain/interp/\(int_sched\)\$|$tmp/\1|" -e "s|^toolchain/interp/\(int_exec\)\$|$tmp/\1|" "$list")
# The module paths of the repository have no spaces.
# shellcheck disable=SC2086
sh toolchain/build-tool.sh "$compiler" "$here/main.mkt" "$out" --std "$standard" -- $modules
