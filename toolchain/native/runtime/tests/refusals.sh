#!/bin/sh
# Change one thing in an executable or in one of its two objects.
# verify.sh must refuse each change and name the part.
#   sh refusals.sh TAMPER PROGRAM.o RUNTIME.o WORK
# TAMPER is tamper.c, compiled. JOBS limits the parallel cases (4 by default).
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
runtime=$here/..

# One case: FILE, CHANGE and the text that the message must have, divided
# by |. The other two files are the unchanged ones.
if [ "$1" = case ]; then
    work=$2 line=$3
    file=${line%%|*} rest=${line#*|}
    change=${rest%%|*} expected=${rest#*|}
    case=$work/cases/$(echo "$file $change" | tr ' ,' '__')
    mkdir -p "$case"
    executable=$work/executable program=$work/program.o object=$work/runtime.o
    "$work/tamper" "$work/$file" $change "$case/$file" || { echo "FAIL $line: no such change"; exit 0; }
    cmp -s "$work/$file" "$case/$file" && { echo "FAIL $line: nothing changed"; exit 0; }
    case $file in
        executable) executable=$case/$file ;;
        program.o) program=$case/$file ;;
        runtime.o) object=$case/$file ;;
    esac
    status=0
    sh "$here/../verify.sh" "$executable" "$program" "$object" > "$case/log" 2>&1 || status=$?
    if [ "$status" -ne 1 ]; then echo "FAIL $line: status $status"
    elif ! grep -q "$expected" "$case/log"; then echo "FAIL $line: $(tail -1 "$case/log")"
    elif grep -q 'do not link\|cannot read\|\.txt\|defines the ext' "$case/log"; then echo "ok link $line"
    elif grep -q 'the code\|the data\|the imports' "$case/log"; then echo "ok bytes $line"
    else echo "ok rest $line"; fi
    exit 0
fi

mkdir -p "$4/cases"
work=$(CDPATH='' cd "$4" && pwd -P)
cp "$1" "$work/tamper"
cp "$2" "$work/program.o"
cp "$3" "$work/runtime.o"
sh "$runtime/link.sh" "$work/program.o" "$work/runtime.o" "$work/executable"
sh "$runtime/verify.sh" "$work/executable" "$work/program.o" "$work/runtime.o"

imports='the imports and symbols'
{
    cat <<EOF
executable|flip __TEXT,__text 0|differ: the code\.
executable|flip __TEXT,__text 101|differ: the code\.
executable|flip __TEXT,__const 0|differ: the data\.
executable|flip __TEXT,__cstring 3|differ: the data\.
executable|flip __TEXT,__objects 0|differ: the digests of the objects\.
executable|flip __TEXT,__stubs 5|differ: $imports\.
executable|flip __DATA_CONST,__got 0|differ: $imports\.
executable|flip fixups 0|differ: $imports\.
executable|flip symbols 4|differ: $imports\.
executable|flip strings 9|differ: $imports\.
executable|flip indirect 0|differ: $imports\.
executable|flip signature 60|differ: the signature\.
executable|flip header 25|differ: the load commands\.
executable|flip commands 4|differ: the load commands\.
executable|flip commands 700|differ: the load commands\.
executable|grow __DATA,__bss 16|differ: the load commands\.
executable|rename _printf _putw|differ: $imports\.
executable|rename _putchar _system|differ: $imports\.
executable|imports 1|differ: $imports\.
executable|imports -1|differ: $imports\.
executable|remove _free|$imports
executable|cut 1|bytes instead of
executable|cut 20000|bytes instead of
executable|extend 1|bytes instead of
program.o|flip __TEXT,__text 0|the code
program.o|flip __TEXT,__const 0|the data
program.o|grow __DATA,__bss 16|the load commands
program.o|flip header 25|refused
program.o|flip symbols 6|refused
program.o|rename _mk_print_bytes _mk_eprint_byte|imports _mk_eprint_byte, which programs.txt does not list
program.o|rename _mk_print_bytes _mk_println|the code
program.o|rename _free _exit|imports _exit, which programs.txt does not list
program.o|rename _mk_entry _mk_entr|defines the external symbols _mk_entr instead
program.o|section __TEXT,__const __cons|has the section __TEXT,__cons with flags
program.o|add _system|imports _system, which programs.txt does not list
program.o|add _mk_read_byte|the digests of the objects
program.o|remove _free|.
program.o|remove _mk_print_bytes|.
program.o|extend 1|the digests of the objects
program.o|cut 40|.
runtime.o|flip __TEXT,__text 0|the code
runtime.o|flip __TEXT,__cstring 0|the data
runtime.o|rename _printf _putw|imports _putw, which imports.txt does not list
runtime.o|rename _exit _abs|imports _abs, which imports.txt does not list
runtime.o|add _system|imports _system, which imports.txt does not list
runtime.o|remove _putchar|does not import _putchar, which imports.txt lists
runtime.o|extend 1|the digests of the objects
runtime.o|relocation 0 symbol|.
runtime.o|relocation 0 type|.
runtime.o|relocation 0 addend|.
EOF
    # Every relocation of the program, with another symbol and with one of
    # the other changes. FIELDS selects the changes for all of them.
    count=$("$work/tamper" "$work/program.o" show relocations)
    n=0
    while [ "$n" -lt "$count" ]; do
        case $((n % 3)) in 0) other=address ;; 1) other=type ;; 2) other=addend ;; esac
        for field in ${FIELDS:-symbol $other}; do echo "program.o|relocation $n $field|."; done
        n=$((n + 1))
    done
} > "$work/list"
tr '\n' '\0' < "$work/list" | xargs -0 -n 1 -P "${JOBS:-4}" sh "$here/refusals.sh" case "$work" > "$work/log"
grep '^FAIL' "$work/log" && exit 1
[ "$(grep -c '^ok' "$work/log")" -eq "$(wc -l < "$work/list")" ] || { echo 'FAIL: cases are missing'; exit 1; }

# The linker writes the same code when the new target of an ADRP is in the
# same page. Only the digests show such a change.
grep -q '^ok rest program.o|relocation [0-9]* symbol' "$work/log" ||
    { echo 'FAIL: no changed relocation leaves the linked code as it was'; exit 1; }
awk '{ n[$2]++ } END { printf "%d changes are refused: %d do not link, %d show in code, data or imports, %d only in digests, load commands, signature or size\n", NR, n["link"], n["bytes"], n["rest"] }' "$work/log"
