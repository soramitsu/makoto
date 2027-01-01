#!/bin/sh
# Build the native compiler, or a Makoto program with it.
#   sh build.sh tools SEED TOOLS             build all of TOOLS through C
#   sh build.sh native|flow|arm64|core|layout|runtime SEED TOOLS
#   sh build.sh native-linux|arm64-linux SEED TOOLS
#   sh build.sh source [linux]               the framed source of native
#   sh build.sh object TOOLS SOURCE OUTPUT.o
#   sh build.sh program TOOLS SOURCE OUTPUT
# SEED is the Makoto bootstrap compiler. TOOLS/native reads a framed source
# and writes an object. TOOLS/flow and TOOLS/arm64 are its two halves, with
# Flow text between them, TOOLS/core writes the C of the same Core, for
# comparison, TOOLS/layout prints its sizes and offsets as C assertions,
# and TOOLS/runtime.o is the C runtime. A program never passes through C.
# The tools for Linux write ELF objects, which linux/link.sh links.
# SOURCE_ROOT selects another copy of the modules here, and OPTIMIZE another
# level than -O1 for the C of the tools.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() { sed -n '2,16s/^# *//p' "$0" >&2; exit 2; }
[ "$#" -ge 1 ] || usage
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-native.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arm64/target.sh"
own=${SOURCE_ROOT:-$here}
std=$here/../../std

uses() { sed -n 's/^use std::\([a-z_0-9]*\)::.*/\1/p' "$1"; }

# Frame a root with its modules. They come from here, core/, arm64/ and
# toolchain/src, which have no module name in common. A module that imports
# from std:: brings that module with it, under the name that the seed's
# package driver gives it.
frame() {
    dir=$(mktemp -d "$tmp/src.XXXXXXXX")
    names=$(sed -n 's/^mod \([a-z_0-9]*\);$/\1/p' "$1")
    library=
    for name in $names; do
        from=
        for root in "$own" "$here/core" "$here/arm64" "$here/../src"; do
            [ ! -f "$root/$name.mkt" ] || { from=$root; break; }
        done
        [ -n "$from" ] || { echo "build.sh: no module $name" >&2; exit 1; }
        for part in '' .spec .proof; do
            [ ! -f "$from/$name$part.mkt" ] || cp "$from/$name$part.mkt" "$dir/"
        done
        # Text in toolchain/src may contain std:: without importing it.
        if [ "$from" = "$here/arm64" ]; then library="$library $name"; fi
    done
    used=
    queue=$(for name in $library; do uses "$dir/$name.mkt"; done | sort -u)
    while [ -n "$queue" ]; do
        next=
        for name in $queue; do
            case " $used " in *" $name "*) continue ;; esac
            used="$used $name"
            for part in '' .spec .proof; do
                [ ! -f "$std/$name$part.mkt" ] || sed 's/std::/__std_/g' "$std/$name$part.mkt" > "$dir/__std_$name$part.mkt"
            done
            next="$next $(uses "$std/$name.mkt")"
        done
        queue=$(for name in $next; do echo "$name"; done | sort -u)
    done
    for name in $library; do
        for part in '' .spec .proof; do
            [ ! -f "$dir/$name$part.mkt" ] || { sed 's/std::/__std_/g' "$dir/$name$part.mkt" > "$dir/new"; mv "$dir/new" "$dir/$name$part.mkt"; }
        done
    done
    order=$(for name in $used; do echo "__std_$name"; done | sort)
    { for name in $order; do echo "mod $name;"; done; cat "$1"; } > "$dir/main.mkt"
    # Every name comes from the patterns above.
    sh "$here/../input.sh" "$dir" $order $names
}

# compile NAME ROOT: build one tool through C.
compile() {
    frame "$2" > "$tmp/$1.input"
    "$seed" < "$tmp/$1.input" > "$tmp/$1.c" || { echo "build.sh: the seed refuses $1: $(tail -c 300 "$tmp/$1.c")" >&2; exit 1; }
    cc -std=c11 "${OPTIMIZE:--O1}" -Werror=return-type "$tmp/$1.c" -o "$tmp/$1"
    mv "$tmp/$1" "$tools/$1"
}

# linux ROOT: the same root for the other target.
linux() { cp "$1" "$tmp/linux.mkt"; for_linux "$tmp/linux.mkt"; }

one() {
    case $1 in
        native) compile native "$own/main.mkt" ;;
        flow) compile flow "$own/flow/main.mkt" ;;
        arm64) compile arm64 "$here/arm64/main.mkt" ;;
        native-linux) linux "$own/main.mkt"; compile native-linux "$tmp/linux.mkt" ;;
        arm64-linux) linux "$here/arm64/main.mkt"; compile arm64-linux "$tmp/linux.mkt" ;;
        layout) compile layout "$here/tests/layout.mkt" ;;
        core) sh "$here/core/build.sh" "$seed" "$tmp/core" && mv "$tmp/core/main" "$tools/core" ;;
        runtime) sh "$here/runtime/build.sh" "$tools/runtime.o" ;;
    esac
}

case $1 in
    tools|native|flow|arm64|core|layout|runtime|native-linux|arm64-linux)
        [ "$#" -eq 3 ] || usage
        seed=$2 tools=$3
        mkdir -p "$tools"
        if [ "$1" != tools ]; then one "$1"; exit; fi
        jobs=
        for tool in native flow arm64 core layout runtime; do one "$tool" & jobs="$jobs $!"; done
        for job in $jobs; do wait "$job" || exit 1; done ;;
    source)
        if [ "$#" -eq 1 ]; then frame "$own/main.mkt"; exit; fi
        [ "$#" -eq 2 ] && [ "$2" = linux ] || usage
        linux "$own/main.mkt"
        frame "$tmp/linux.mkt" ;;
    object)
        [ "$#" -eq 4 ] || usage
        "$2/native" < "$3" > "$tmp/program.o"
        mv "$tmp/program.o" "$4" ;;
    program)
        [ "$#" -eq 4 ] || usage
        "$2/native" < "$3" > "$tmp/program.o"
        sh "$here/runtime/link.sh" "$tmp/program.o" "$2/runtime.o" "$4" ;;
    *) usage ;;
esac
