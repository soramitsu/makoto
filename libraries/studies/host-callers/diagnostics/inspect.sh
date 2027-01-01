#!/bin/sh
# Compare the goals of one exported package with its coverage report, measure
# its specification rules, and run its tests and examples.
#   inspect.sh TOOLS EXPORT NAME [--closed-tests] [--open-goals] [--run | --outcomes] < INVENTORY
#   inspect.sh TOOLS EXPORT NAME --check-paths
# TOOLS is a directory that ../../core.sh has filled. inspect.mkt describes the
# inventory and the lines it prints. --closed-tests asks for the goals of
# makoto-linear/5. --run also runs the tests and examples, and requires every
# item with an open goal to be a test. --outcomes runs the examples and requires
# the stated outcome of each from the run. --check-paths only runs the two
# configuration readers without scratch space.
set -eu
export LC_ALL=C
usage() { sed -n '4,5s/^#   /usage: /p' "$0" >&2; exit 2; }
[ "$#" -ge 3 ] || usage
root=$(CDPATH='' cd "$(dirname "$0")/../../../.." && pwd -P)
tools=$(CDPATH='' cd "$1" && pwd -P)
export=$(CDPATH='' cd "$2" && pwd -P)
name=$3
shift 3
closed='' detailed='' run='' outcomes='' paths=''
for option do
    case $option in
        --closed-tests) closed=$option ;;
        --open-goals) detailed=$option ;;
        --run) run=1 ;;
        --outcomes) outcomes=1 ;;
        --check-paths) paths=1 ;;
        *) usage ;;
    esac
done
bin=${BIN:-"$root/target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inspect.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
"$tools/makotoc" emit-core --std "$root/std" "$export/$name" > "$work/core.json"
if [ -n "$paths" ]; then
    [ -z "$closed$detailed$run$outcomes" ] || usage
    "$tools/cases" paths "$work/core.json"
    exit
fi
cat > "$work/inventory"
# The modules of the linked packages share one namespace. A second file with
# the same name would leave a place ambiguous.
mkdir "$work/sources" "$work/sources/src"
for file in "$export"/*/src/*.mkt; do
    place=$work/sources/src/${file##*/}
    [ ! -e "$place" ] || { echo "inspect.sh: duplicate linked file ${file##*/}" >&2; exit 1; }
    cp "$file" "$place"
done
# The front end writes the root module of a library itself. It has no goals.
root_module=$work/sources/src/main.mkt
written=
if [ ! -e "$root_module" ]; then : > "$root_module"; written=1; fi
: > "$work/verdicts"
# shellcheck disable=SC2086
"$tools/core-obligations" --rules=2 $closed "--sources=$work/sources" "--report=$work/verdicts" "$work/core.json" > "$work/goals"
if [ -n "$written" ] && grep -q '"location":"src/main\.mkt' "$work/goals"; then
    echo "inspect.sh: a goal in the generated root module" >&2
    exit 1
fi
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
if [ -n "$outcomes" ]; then "$tools/cases" outcomes "$work/core.json"; fi
