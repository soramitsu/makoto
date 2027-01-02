#!/bin/sh
# Exercise the packaged Windows stage or its build with host/windows/stand_in.
set -eu
test "$#" = 2 || { echo 'usage: check.sh LEARN_MINIMIZE MAKOTOC' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
absolute() { case $1 in /*|?:/*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
stage=$(absolute "$1")
makotoc=$(absolute "$2")
work=$(mktemp -d "${TMPDIR:-/tmp}/minimize-windows.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/../tests/packages/minimize" "$work/package"
(
    cd "$work"
    "$makotoc" emit-core package > core
    refuse() {
        rc=0
        "$stage" core options - - "$1" > out 2> err || rc=$?
        test "$rc" = 1 && test ! -e saved.json || exit 1
    }

    # The usual validation must still precede interpreter startup.
    printf '%s\0' --item calibration::nothing --minimize > options
    refuse human
    test ! -s out
    grep -Fx 'error[K0603]: unknown function `calibration::nothing`' err > /dev/null

    printf '%s\0' --item calibration::level --minimize --probes 1 --save saved.json > options
    reason='learn --minimize requires a POSIX host for the interpreter process'
    refuse human
    test ! -s out
    grep -Fx "error[K0603]: $reason" err > /dev/null
    refuse json
    test ! -s err
    printf '{"code":"K0603","kind":"diagnostic","labels":[],"location":null,"message":"%s","notes":[],"schema":"makoto.kamotsu.message.v0","severity":"error"}\n' "$reason" | cmp - out
)
echo 'Windows search checked the objective and refused the unavailable worker without writing a checkpoint.'
