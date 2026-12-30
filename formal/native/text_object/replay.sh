#!/bin/sh
# Replay the already-generated object candidate in its own module search path.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
out=$1
tail -n +2 "$2" > "$out/TextObjectCandidate.lean"
cd "$here/../lean"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for module in TextCopy TextObject TextObjectCandidate; do
    dir=$here
    if [ "$module" = TextObjectCandidate ]; then dir=$out; fi
    lake env lean -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean"
done
lake env leanchecker TextObjectCandidate
