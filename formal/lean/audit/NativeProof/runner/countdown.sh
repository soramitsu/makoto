#!/usr/bin/env bash
# Observe the walk of ob_schemas.mkt over two sets of inputs and compare the
# Lean module with the reviewed one.
#   countdown.sh countdown_guard_keys|countdown_occurrences [--write]
# The walk is private and keeps no record. The program is therefore built
# with a copy of the module that has four additions, each at a statement that
# must occur exactly once, and the functions of production/countdown_walk.mkt.in.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
key=${1-}
case "$key" in
    countdown_guard_keys) unit=CountdownGuardObserved ;;
    countdown_occurrences) unit=CountdownOccurrenceObserved ;;
    *) exit 2 ;;
esac
usage() {
    echo "usage: lowering.sh $key [--write]"
    exit "$1"
}
shift
write=false
for arg in "$@"; do
    case "$arg" in
        --write) write=true ;;
        -h|--help) usage 0 ;;
        *) usage 2 >&2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/countdown-walk.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/production/tools.sh"

if [[ -z ${COUNTDOWN_OBSERVER:-} ]]; then
    cp "$root/toolchain/obligations/ob_schemas.mkt" "$work/walk"
    insert() {
        production_change "$work/walk" "$1" "$2" > "$work/changed"
        mv "$work/changed" "$work/walk"
    }
    insert '    calls: u64,' '    calls: u64, seen: Vec<u64>,'
    insert 'calls: 0, why: 0 };' 'calls: 0, seen: vec_new(), why: 0 };'
    line='let guard = walk(&mut x,arg_part_5,d,&mut t)?;'
    insert "$line" "$line push(&mut x.seen,1); push(&mut x.seen,guard); push(&mut x.seen,arg_part_5);"
    line='descends(&mut x,&keys,&mut t)?;'
    insert "$line" "let at = x.a; push(&mut x.seen,2); push(&mut x.seen,x.params[at]); push(&mut x.seen,keys[at]); push(&mut x.seen,arg(&t,a,at+1)); push(&mut x.seen,x.facts.len() as u64); np_map::append(&mut x.seen,&x.facts); $line"
    cat "$work/walk" "$here/production/countdown_walk.mkt.in" > "$work/ob_schemas.mkt"
    production_observer countdown COUNTDOWN_OBSERVER "ob_schemas=$work/ob_schemas"
fi

if [[ $key = countdown_guard_keys ]]; then
    "$COUNTDOWN_OBSERVER" conditions > "$work/observations"
else
    production_makotoc
    example() {
        production_package "$work/$1" countdown_occurrence
        printf 'mod model;\n\nfn main() {}\n' > "$work/$1/src/main.mkt"
        cat > "$work/$1/src/model.spec.mkt" <<MAKOTO
pub spec fn count(n: int) -> int
    requires n >= 0
    decreases n
{
    if n < 1 { count(n - 2) } else { count($2) }
}
MAKOTO
        : > "$work/$1/src/model.mkt"
        "$MAKOTOC" emit-core --std "$root/std" "$work/$1" > "$work/$1.core"
    }
    example original 'n - 1'
    example dividing 'n / 2'
    example unchanged 'n'
    "$COUNTDOWN_OBSERVER" declarations "$work/original.core" "$work/dividing.core" "$work/unchanged.core" > "$work/observations"
fi
awk -v values="$work/observations" '
    {
        at = index($0, "@observations@")
        if (!at) { print; next }
        found++
        printf "%s", substr($0, 1, at - 1)
        while ((getline line < values) > 0) print line
        print substr($0, at + length("@observations@"))
    }
    END { exit found != 1 }' "$here/runner/$key.lean.in" > "$work/0.lean"
if ! "$write"; then diff -u "$here/$unit.lean" "$work/0.lean"; fi
if [[ $key = countdown_occurrences ]]; then
    echo "Compared the admitted two-call recursive declaration, both branch scopes, exact raw recursive arguments, the division variant, and the nondecreasing edit."
else
    echo "Compared eight compiled guards at both polarities and two typed refusals."
fi
if "$write"; then cp "$work/0.lean" "$here/$unit.lean"; fi
