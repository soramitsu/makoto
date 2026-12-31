#!/bin/sh
# Compare the declarations of translate with the Lean binder table.
set -eu
case "$#:${1-}" in
    0:) variants=1 ;;
    1:--mutations) variants=7 ;;
    *) echo "usage: $0 [--mutations]" >&2; exit 2 ;;
esac
. "$(dirname "$0")/probe.sh"
. "$here/production/tools.sh"
i=0
while [ "$i" -lt "$variants" ]; do
    "$probe" declared "$root/toolchain/nativeproof/np_lower.mkt" "$i" > "$work/edited"
    # The copy records its state after the declarations and stops there.
    production_change "$work/edited" '    // The conclusion must translate in full.' \
        '    if s.terms == 0 { see_state(&s,&g,&mut t); return false; } // The conclusion must translate in full.' \
        > "$work/lower_$i.mkt"
    i=$((i+1))
done
production_visitors "$work/lowerer" "$variants" probe_visitors visitors probes
: > "$work/none"
"$work/lowerer" declarations "$work/none" > "$work/observed"
cp "$here/probes/mixed_declarations.lean.in" "$work/Observed.lean"
cd "$formal"
lean=$(lake env which lean)
paths=$(lake env printenv LEAN_PATH)
LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$paths" "$lean" -DwarningAsError=true --run "$work/Observed.lean" > "$work/expected"
"$probe" tables "$work/observed" "$work/expected" "$variants"
