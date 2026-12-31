#!/bin/sh
# Build one program of the check.
#   sh program.sh SEED OUT NAME
# NAME is writer, errors, or an error of mutants.txt in the writer's own
# source, which goes to OUT/mutant.NAME.
set -eu
seed=$1 out=$2 name=$3
tests=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
case $name in
writer) to=$out/writer ;;
errors)
    to=$out/errors
    # It writes every program many times.
    MAIN=$tests/errors.mkt OPTIMIZE=-O1
    export MAIN OPTIMIZE
    ;;
*)
    to=$out/mutant.$name
    JSON=$to.source
    export JSON
    mkdir -p "$JSON"
    cp "$tests/.."/*.mkt "$JSON/"
    file=$(awk -F '|' -v n="$name" '$1 == n { print $2 }' "$tests/mutants.txt")
    edit=$(sed -n "s/^$name|$file|//p" "$tests/mutants.txt")
    sed "$edit" "$tests/../$file" > "$JSON/$file"
    if cmp -s "$tests/../$file" "$JSON/$file"; then
        echo "FAIL mutant $name changes nothing"
        exit 0
    fi
    ;;
esac
if ! sh "$tests/../build.sh" "$seed" "$to" > "$to.log" 2>&1; then
    echo "FAIL cannot build $name: $(tail -n 1 "$to.log" | cut -c 1-300)"
fi
