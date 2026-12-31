#!/bin/sh
# Build the backend, or a Flow program with it. The C compiler compiles
# the seed's output for the backend itself and the runtime. It never sees
# the program, only links its object.
#   sh build.sh tool SEED OUTPUT                 build the backend
#   sh build.sh object BACKEND PROGRAM.flow OUTPUT.o
#   sh build.sh program BACKEND PROGRAM.flow OUTPUT
# SEED is the Makoto bootstrap compiler. SOURCE selects another copy of
# the backend's modules for the tool, MAIN another root module, MODULES
# its other modules, and OPTIMIZE another level than -O2. TARGET=linux gives
# the tool that writes ELF objects. RUNTIME names a runtime object for a
# program that exists already.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() { sed -n '2,12s/^# *//p' "$0" >&2; exit 2; }
[ "$#" -ge 3 ] || usage
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-arm64.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/target.sh"

case $1 in
    tool)
        [ "$#" -eq 3 ] || usage
        source=${SOURCE:-$here}
        mkdir "$tmp/src"
        cp "$source/${MAIN:-main}.mkt" "$tmp/src/main.mkt"
        case ${TARGET:-macos} in
            macos) ;;
            linux) for_linux "$tmp/src/main.mkt" ;;
            *) echo "build.sh: no target $TARGET" >&2; exit 2 ;;
        esac
        for name in ${MODULES:-flow check encode generate object elf backend}; do cp "$source/$name.mkt" "$tmp/src/"; done
        # Every name was that of a file above.
        sh "$here/../../input.sh" "$tmp/src" ${MODULES:-flow check encode generate object elf backend} > "$tmp/input"
        "$2" < "$tmp/input" > "$tmp/tool.c"
        "${CC:-cc}" -std=c11 "${OPTIMIZE:--O2}" -Werror=return-type "$tmp/tool.c" -o "$3" ;;
    object|program)
        [ "$#" -eq 4 ] || usage
        "$2" < "$3" > "$tmp/program.o"
        if [ "$1" = object ]; then mv "$tmp/program.o" "$4"; exit; fi
        if [ -z "${RUNTIME:-}" ]; then
            RUNTIME=$tmp/runtime.o
            sh "$here/../runtime/build.sh" "$RUNTIME"
        fi
        sh "$here/../runtime/link.sh" "$tmp/program.o" "$RUNTIME" "$4" ;;
    *) usage ;;
esac
