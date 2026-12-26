#!/bin/sh
# Frame an explicit list of flat modules for the compiler's standard input.
# The root and every implementation and companion are passed byte for byte.
set -eu
src=${1:?expected source directory}
shift
cat "$src/main.mkt"
for name do
    case "$name" in ''|*[!a-zA-Z_0-9]*) exit 2;; esac
    printf '\n#file %s\n' "$name"
    cat "$src/$name.mkt"
done
for name do
    if [ -f "$src/$name.spec.mkt" ]; then
        printf '\n#spec %s\n' "$name"
        cat "$src/$name.spec.mkt"
        if [ -f "$src/$name.proof.mkt" ]; then
            printf '\n#proof %s\n' "$name"
            cat "$src/$name.proof.mkt"
        fi
    elif [ -f "$src/$name.proof.mkt" ]; then
        exit 2
    fi
done
