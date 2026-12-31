#!/bin/sh
# Compare the goals of one exported package with its coverage report, measure
# its specification rules, and run its tests and examples.
#   inspect.sh TOOLS EXPORT NAME [--closed-tests] [--open-goals] [--run] < INVENTORY
#   inspect.sh TOOLS EXPORT NAME --check-paths
# TOOLS is a directory that ../../core.sh has filled. inspect.mkt describes the
# inventory and the lines it prints. --closed-tests asks for the goals of
# makoto-linear/5. --run also runs the tests and examples, and requires every
# item with an open goal to be a test. --check-paths only runs the two
# configuration readers without scratch space.
# The goals come from the Core program alone. The sources only give the line and
# column of a goal, and core-obligations does not compare them with the program.
# So they are copied before the export is read and compared with it at the end.
set -eu
export LC_ALL=C
usage() { sed -n '4,5s/^#   /usage: /p' "$0" >&2; exit 2; }
[ "$#" -ge 3 ] || usage
root=$(CDPATH='' cd "$(dirname "$0")/../../../.." && pwd -P)
tools=$(CDPATH='' cd "$1" && pwd -P)
export=$(CDPATH='' cd "$2" && pwd -P)
name=$3
shift 3
closed='' detailed='' run='' paths=''
for option do
    case $option in
        --closed-tests) closed=$option ;;
        --open-goals) detailed=$option ;;
        --run) run=1 ;;
        --check-paths) paths=1 ;;
        *) usage ;;
    esac
done
bin=${BIN:-"$root/target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inspect.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
read_export() { "$tools/makotoc" emit-core --std "$root/std" "$export/$name" > "$work/core.json"; }
if [ -n "$paths" ]; then
    [ -z "$closed$detailed$run" ] || usage
    read_export
    "$tools/cases" paths "$work/core.json"
    exit
fi
cat > "$work/inventory"
# The modules of the linked packages share one namespace. A second file with
# the same name would leave a place ambiguous.
mkdir "$work/sources" "$work/sources/src"
copied=0
for file in "$export"/*/src/*.mkt; do
    place=$work/sources/src/${file##*/}
    [ ! -e "$place" ] || { echo "inspect.sh: duplicate linked file ${file##*/}" >&2; exit 1; }
    cp "$file" "$place"
    copied=$((copied + 1))
done
read_export
# The front end supplies this file for a library (toolchain/front/fr_package.mkt).
[ -e "$work/sources/src/main.mkt" ] || printf 'fn main() {}\n' > "$work/sources/src/main.mkt"
: > "$work/verdicts"
# shellcheck disable=SC2086
"$tools/core-obligations" --rules=2 $closed "--sources=$work/sources" "--report=$work/verdicts" "$work/core.json" > "$work/goals"
"$bin/makoto-package" lock "$export/$name" > "$work/lock"
"$bin/makoto-package" locked "$export/$name" "$work/lock" > "$work/linked"
policy=$export/$name/Kotowari.toml
[ -f "$policy" ] || policy=-
# shellcheck disable=SC2086
"$tools/inspect" "$work/core.json" "$work/goals" "$work/linked" "$policy" $detailed < "$work/inventory"
if [ -n "$run" ]; then
    awk -F '\t' '$4 == "open" { sub(/#.*/, "", $1); print $1 }' "$work/inventory" | sort -u > "$work/items"
    "$tools/cases" run "$work/core.json" "$work/items"
fi
for file in "$export"/*/src/*.mkt; do
    cmp -s "$file" "$work/sources/src/${file##*/}" || { copied=changed; break; }
    copied=$((copied - 1))
done
[ "$copied" = 0 ] || { echo "inspect.sh: the export changed during the run" >&2; exit 1; }
