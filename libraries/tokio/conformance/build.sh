#!/bin/sh
# Build a conformance program with the Makoto tools in BIN.
#
# usage: build.sh checked|plain PACKAGE OUTPUT [MODULE]
#
# PACKAGE is libraries/NAME/conformance/PROGRAM and the libraries it needs are
# beside NAME. A checked build tests every contract while it runs. SANITIZE=1
# adds the address and undefined behavior sanitizers. TESTS=1 builds a program
# that runs the linked tests and examples instead of main. It needs a checked
# build, the only one that marks the examples the compiler omits, and prints how
# many there are of each.
#
# makoto-package refuses the [runtime] table of a manifest. The build works on
# a copy without that table, so the program runs with the fixed settings of
# the self-hosted runtime: one thread for each task and at most 127 open handles.
#
# Both compilers check loop invariants and run proof blocks. PROOFS=0 leaves
# them out of the copy, for a library where these go over whole buffers or call
# a deeply recursive model. The number left out is printed.
#
# MODULE is moved to the end of the source. makoto-checked looks up an
# imported enum that holds records only in the last module.
set -eu
usage() {
    echo "usage: $0 checked|plain PACKAGE OUTPUT [MODULE]" >&2
    exit 2
}
[ "$#" -eq 3 ] || [ "$#" -eq 4 ] || usage
case $1 in
checked) tool=makoto-checked ;;
plain) tool=makoto-seed ;;
*) usage ;;
esac
if [ "${TESTS:-0}" = 1 ] && [ "$1" != checked ]; then
    echo "$0: TESTS=1 needs a checked build" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
package=$(CDPATH='' cd "$2" && pwd -P)
output=$3
last=${4-}
libraries=${package%/*/*/*}
stage=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conformance.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
trap 'exit 1' HUP INT TERM

dependencies() { # MANIFEST
    awk '/^\[/ { on = $0 == "[dependencies]" }
        on && match($0, /path = "[^"]*"/) { print substr($0, RSTART + 8, RLENGTH - 9) }' "$1"
}

# Copy the package and all it depends on, keeping their places.
root=${package#"$libraries/"}
todo=$root
while [ -n "$todo" ]; do
    next=
    for name in $todo; do
        [ ! -e "$stage/$name/Kamotsu.toml" ] || continue
        mkdir -p "$stage/$name"
        awk '/^\[/ { skip = $0 == "[runtime]" } !skip' "$libraries/$name/Kamotsu.toml" > "$stage/$name/Kamotsu.toml"
        cp -R "$libraries/$name/src" "$stage/$name/src"
        for path in $(dependencies "$stage/$name/Kamotsu.toml"); do
            if [ ! -f "$libraries/$name/$path/Kamotsu.toml" ]; then
                echo "$0: $libraries/$name/$path is missing, run libraries/checkout.py" >&2
                exit 1
            fi
            path=$(CDPATH='' cd "$libraries/$name/$path" && pwd -P)
            next="$next ${path#"$libraries/"}"
        done
    done
    todo=$next
done

"$bin/makoto-package" source "$stage/$root" > "$stage/source"
if [ -n "$last" ]; then
    awk -v last="#spec $last" '
        /^#(file|spec|proof) / { on = $0 == last; found += on }
        on { held = held $0 "\n"; next }
        { print }
        END { printf "%s", held; exit !found }' "$stage/source" > "$stage/ordered"
    mv "$stage/ordered" "$stage/source"
fi
if [ "${PROOFS:-1}" = 0 ]; then
    # An invariant ends at the next clause or at the brace that opens the body.
    # A proof block ends at the brace below its first word.
    awk -v count="$stage/count" '
        block != "" { if ($0 == block) block = ""; next }
        /^ *proof \{$/ { block = $0; sub(/proof \{$/, "}", block); blocks++; next }
        /^ *(invariant|decreases)( |$)/ || /^ *\{/ { skip = 0 }
        /^ *invariant( |$)/ { skip = 1; invariants++ }
        !skip
        END {
            print invariants + 0 " loop invariants and " blocks + 0 " proof blocks" > count
            exit block != ""
        }' "$stage/source" > "$stage/erased"
    mv "$stage/erased" "$stage/source"
    echo "Built $root without the $(cat "$stage/count") of its sources"
fi
"$bin/$tool" < "$stage/source" > "$stage/program.c"
set -- -std=c11 -O1 -pthread -Werror=return-type -Werror=incompatible-pointer-types
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
if [ "${TESTS:-0}" = 1 ]; then
    set -- "$@" -DMAKOTO_TEST
    tests=$(grep -c '^#\[test\]' "$stage/source" || :)
    examples=$(grep -c '^example ' "$stage/source" || :)
    omitted=$(grep -c '^#error unsupported Makoto example' "$stage/program.c" || :)
    echo "$tests tests and $((examples - omitted)) examples to run. Examples the compiler omits: $omitted."
fi
hosts=
if grep -q '^#include <openssl/' "$stage/program.c"; then
    hosts=$(pkg-config --cflags --libs openssl)
fi
# shellcheck disable=SC2086
"${CC:-cc}" "$@" "$stage/program.c" $hosts -o "$output"
