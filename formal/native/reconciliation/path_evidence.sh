#!/bin/sh
# The archive and any solver output are untrusted data. Invoke RUP
# only on private copies of the regenerated formula and the proof.
set -eu
usage() {
    echo 'usage: path_evidence.sh --problem FILE (--replay DIR | --produce DIR --cadical FILE) [--mutations] [--timeout SECONDS]'
}
invalid() { usage >&2; exit 2; }
problem='' mode='' archive='' solver='' mutations=no timeout=120
while test "$#" -gt 0; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --mutations) mutations=yes; shift; continue ;;
        --*=*) key=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; key=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $key in
        --problem) problem=$value ;;
        --produce|--replay) test -z "$mode" || invalid; mode=$key archive=$value ;;
        --cadical) solver=$value ;;
        --timeout) timeout=$value ;;
        *) invalid ;;
    esac
done
test -n "$problem" && test -n "$mode" || invalid
if test "$mode" = --produce; then test -n "$solver" || invalid
else test -z "$solver" || invalid
fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$2/src" "$2/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
driver=${PATH_CONTROLS:-$(build path_controls "$here/path_controls")}
case $driver in /*) ;; *) driver=$PWD/$driver ;; esac
enter=${PATH_ENTER:-$work/enter}
if test -z "${PATH_ENTER:-}"; then
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$here/path_controls/enter.c" -o "$enter"
fi
small=${MAKOTO_RUP_CHECK:-$work/rup_check/target/debug/rup_check}
stream=${MAKOTO_STREAM_RUP:-$work/rup}
verify() {
    case $1 in
        native)
            if ! test -x "$small"; then build rup_check "$here/../rup_check" >/dev/null || return 1; fi
            verifier=$small ;;
        stream)
            if ! test -x "$stream"; then
                "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$here/../rup.cpp" -o "$stream" || return 1
            fi
            verifier=$stream ;;
        *) return 1 ;;
    esac
    "$verifier" "$2/problem.cnf" "$2/refutation.lrat" >/dev/null
}
snapshot() {
    "$enter" --directory "$1" "$driver" snapshot "$work/input" "$2" "${1##*/}"
}
"$driver" input "$problem" >"$work/input"
mkdir "$work/base"
if test "$mode" = --produce; then
    cp "$work/input" "$work/input.cnf"
    status=0
    "$enter" --seconds "$timeout" "$solver" -q --lrat --no-binary "$work/input.cnf" "$work/candidate.lrat" >/dev/null || status=$?
    if test "$status" -ne 20; then
        echo "CaDiCaL did not refute ${archive##*/}" >&2
        exit 1
    fi
    engine=$("$driver" generated "$work/input" "$work/base" "$work/candidate.lrat")
else
    engine=$(snapshot "$archive" "$work/base")
fi
verify "$engine" "$work/base"
cnf=$work/base/problem.cnf
proof=$work/base/refutation.lrat
if test "$mode" = --produce; then
    "$driver" publish "$cnf" "$proof" "$archive" >"$work/receipt"
else
    "$driver" receipt "$cnf" "$proof" >"$work/receipt"
fi
if test "$mutations" = no; then
    cat "$work/receipt"
    exit 0
fi
mkdir "$work/edits" "$work/errors"
"$driver" controls "$cnf" "$proof" "$work/edits" >"$work/expected"
for i in 0 1 2 3 4; do
    dest=$work/check-$i
    mkdir "$dest"
    if { engine=$(snapshot "$work/edits/$i" "$dest") && verify "$engine" "$dest"; } 2>"$work/errors/$i"; then
        echo "accepted proof edit $i" >&2
        exit 1
    fi
done
"$driver" confirm "$work/errors" "$work/expected"
