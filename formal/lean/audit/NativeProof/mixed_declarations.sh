#!/bin/sh
# Compare the initialization prefix of translate with the Lean binder table.
set -eu
case "$#:${1-}" in
    0:) variants=1 ;;
    1:--mutations) variants=7 ;;
    *) echo "usage: $0 [--mutations]" >&2; exit 2 ;;
esac
. "$(dirname "$0")/probe.sh"
translator
"$probe" declarations "$lower" "$here/mixed_declarations.rs" "$variants" > "$work/observe.rs"
observe > "$work/observed"
cp "$here/probes/mixed_declarations.lean.in" "$work/Observed.lean"
cd "$formal"
lean=$(lake env which lean)
paths=$(lake env printenv LEAN_PATH)
LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$paths" "$lean" -DwarningAsError=true --run "$work/Observed.lean" > "$work/expected"
"$probe" tables "$work/observed" "$work/expected" "$variants"
