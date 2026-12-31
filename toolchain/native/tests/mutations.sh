#!/bin/sh
# Check that the comparison notices errors of the lowering. Each case
# changes one place in a copy of it and has to fail in a named program, or
# in the sweep of loop measures, with a given message.
#   sh mutations.sh SEED WORK [NAMES]
#   LIST=broken.txt sh mutations.sh SEED WORK [NAMES]
# WORK is the directory of a finished run of check.sh. NAMES is a regular
# expression for the names of the cases. JOBS limits the parallel ones.
# broken.txt is test 3 of the contract: with these errors, the native
# compiler no longer writes the pinned C.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 work=$2 chosen=${3:-.} jobs=${JOBS:-3} list=$here/${LIST:-mutations.txt}

# mutant NAME FILE OLD NEW KIND PROGRAM MESSAGE. OLD occurs once in FILE.
mutant() {
    dir=$work/mutants/$1
    rm -rf "$dir"
    mkdir -p "$dir/source/flow" "$dir/tools"
    for part in driver extent lower; do cp "$here/../$part.mkt" "$dir/source/"; done
    cp "$here/../flow/main.mkt" "$dir/source/flow/"
    tool=flow
    [ "$5" != layout ] || tool=layout
    awk -v old="$3" -v new="$4" '{
            at = index($0, old)
            if (at) { n++; $0 = substr($0, 1, at - 1) new substr($0, at + length(old)) }
            print
        }
        END { exit n != 1 }' "$here/../$2.mkt" > "$dir/source/$2.mkt" || { echo "$1: the text to change is not in $2.mkt once"; return 1; }
    OPTIMIZE=-O0 SOURCE_ROOT=$dir/source sh "$here/../build.sh" "$tool" "$seed" "$dir/tools" || { echo "$1: the changed lowering does not build"; return 1; }
    cp "$work/tools/arm64" "$work/tools/runtime.o" "$work/tools/heap.o" "$dir/tools/"
    if [ "$5" = layout ]; then
        sh "$here/layout.sh" "$seed" "$dir/tools/layout" "$work/cases/run/$6" 2>&1 | sed "s/^/FAIL layout $6 /" > "$dir/log" || :
    elif [ "$5" = self ]; then
        self=${TOOLCHAIN:-$here/../..}
        sh "$self/input.sh" "$self/src" compiler statements expr storage scan modules symbols tokens number emit lex > "$dir/compiler"
        if "$dir/tools/flow" < "$dir/compiler" > "$dir/flow" 2> "$dir/error" && "$dir/tools/arm64" < "$dir/flow" > "$dir/compiler.o" 2>> "$dir/error"; then
            sh "$here/../runtime/link.sh" "$dir/compiler.o" "$dir/tools/runtime.o" "$dir/native"
            # A wrong compiler may not stop by itself.
            (ulimit -t 120; WORK=$dir/self sh "$here/../self.sh" snapshot "$dir/native") > "$dir/error" 2>&1 || :
        fi
        sed "s/^/FAIL self $6 /" "$dir/error" > "$dir/log"
    elif [ "$5" = sweep ]; then
        TUPLES=200 sh "$here/measures.sh" "$seed" "$dir/tools" "$work/sweep" 2>&1 | sed -n "s/^/FAIL sweep $6 /; / got /p" > "$dir/log"
    else
        sh "$here/case.sh" "$5" "$seed" "$dir/tools" "$work/references" "$work/cases/$5/$6" > "$dir/log"
    fi
    grep -qE "^FAIL $5 $6 .*($7)" "$dir/log" || { echo "$1: not noticed as expected: $(sed -n 1p "$dir/log")"; return 1; }
    echo "noticed $1: $(sed -n "1 { s/^FAIL //; s,/[^ ]*/,,g; p; }" "$dir/log" | cut -c1-110)"
}

if [ "${ONE:-}" ]; then
    # A | in a text is written as ¦ in the list.
    IFS='|' read -r name file old new kind program message <<ROW
$(awk -v name="$ONE" -F '|' '$1 == name' "$list")
ROW
    bar() { printf '%s' "$1" | sed 's/¦/|/g'; }
    mutant "$name" "$file" "$(bar "$old")" "$(bar "$new")" "$kind" "$program" "$(bar "$message")"
    exit
fi
awk -F '|' -v chosen="$chosen" 'NF == 7 && $1 ~ chosen { print $1 }' "$list" > "$work/mutants.list"
total=$(wc -l < "$work/mutants.list" | tr -d ' ')
xargs -P "$jobs" -I NAME env ONE=NAME sh "$here/mutations.sh" "$seed" "$work" < "$work/mutants.list" || exit 1
echo "$total changes to the lowering are noticed"
