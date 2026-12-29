#!/bin/sh
# Replay a guard module and its object. A supplied search path requests
# the logged axiom check used for composed theorems, unless plain is requested.
set -eu
formal=$(CDPATH='' cd -- "$(dirname "$0")/../../../lean" && pwd -P)
[ "$#" = 2 ] || [ "$#" = 3 ] || { [ "$#" = 4 ] && [ "$4" = plain ]; } || exit 2
dir=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)
file=${1##*/}
name=${file%.lean}
out=$(CDPATH='' cd -- "$2" && pwd -P)
cd "$formal"
export LEAN_PATH=${3:-$out}
if [ "$#" != 3 ]; then
    lean -j1 -DwarningAsError=true -R "$dir" -o "$out/$name.olean" "$dir/$file"
else
    log=$out/$name-axioms.log
    lean -j1 -DwarningAsError=true -R "$dir" -o "$out/$name.olean" "$dir/$file" >"$log" ||
        { cat "$log" >&2; exit 1; }
    if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$log"; then
        echo 'unexpected native/sorry axiom' >&2
        exit 1
    else
        [ "$?" -eq 1 ] || exit 1
    fi
fi
leanchecker "$name"
