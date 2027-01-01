#!/bin/sh
# Regenerate nine actual closed claims, then check the proof and CRC refusal.
set -eu
usage() {
    echo "usage: $0 --package PATH" >&2
    exit "$1"
}
case ${1-} in
    --package) [ "$#" -eq 2 ] || usage 2; package=$2 ;;
    --package=*) [ "$#" -eq 1 ] || usage 2; package=${1#*=} ;;
    -h|--help) usage 0 ;;
    *) usage 2 ;;
esac
[ -n "$package" ] || usage 2
path=$(CDPATH='' cd "$package" && pwd -P)
. "$(dirname "$0")/probe.sh"
mkdir "$work/MakotoPkg"
. "$here/production/tools.sh"
production_makotoc
production_observer ground GROUND_OBSERVER
"$MAKOTOC" emit-core --std "$root/std" "$path" > "$work/package.core"
cd "$work"
"$GROUND_OBSERVER" package package.core MakotoPkg/Defs.lean terms
"$probe" ground "$here/GroundPackage.lean.inc" terms "$here/probes/GroundFooter.lean.in" > Ground.lean
check_lean Ground
line=$("$probe" crc-line Ground.lean)
"$probe" wrong-crc Ground.lean > changed
mv changed Ground.lean
if "$lean" -DwarningAsError=true Ground.lean > log 2>&1 || ! grep -Fq "Ground.lean:$line:" log; then
    cat log >&2
    echo 'changed CRC result did not fail at its proof' >&2
    exit 1
fi
printf '%s: 9 original claims proved, their negations rejected by Ukehi, six compact/fixed candidate tests passed, and changed CRC failed independent checking.\n' "$package"
