#!/bin/sh
# Check a generated module, preserving the independent axiom log.
set -eu
out=$1
name=$2
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
cd "$here/../../../lean"
if [ "$name" = StackProbes ]; then
    lean -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean"
else
    log=$out/$name-axioms.log
    if ! lean -j1 -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean" > "$log"; then
        cat "$log" >&2
        exit 1
    fi
    if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$log"; then
        echo "Unexpected axiom in $name" >&2
        exit 1
    fi
fi
leanchecker "$name"
