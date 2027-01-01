#!/bin/sh
# Change one thing in an executable for Linux or in one of its two objects.
# verify.sh must refuse each change and name the part.
#   sh refusals.sh SYSROOT TAMPER PROGRAM.o RUNTIME.o WORK
# TAMPER is tamper.c, compiled. JOBS limits the parallel cases (4 by default).
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)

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
    sh "$here/../verify.sh" "$work/sysroot" "$executable" "$program" "$object" > "$case/log" 2>&1 || status=$?
    if [ "$status" -ne 1 ]; then echo "FAIL $line: status $status"
    elif ! grep -q "$expected" "$case/log"; then echo "FAIL $line: $(tail -1 "$case/log")"
    elif grep -q 'do not link\|cannot read\|\.txt\|defines the ext\|unknown form\|this processor' "$case/log"; then echo "ok link $line"
    elif grep -q 'the code\|the data' "$case/log"; then echo "ok bytes $line"
    else echo "ok rest $line"; fi
    rm -rf "$case"
    exit 0
fi

mkdir -p "$5/cases"
work=$(CDPATH='' cd "$5" && pwd -P)
ln -sfn "$(CDPATH='' cd "$1" && pwd -P)" "$work/sysroot"
cp "$2" "$work/tamper"
cp "$3" "$work/program.o"
cp "$4" "$work/runtime.o"
sh "$here/../link.sh" "$work/sysroot" "$work/program.o" "$work/runtime.o" "$work/executable"
sh "$here/../verify.sh" "$work/sysroot" "$work/executable" "$work/program.o" "$work/runtime.o"

{
    cat <<'LIST'
executable|flip .text 0|differ: the code\.
executable|flip .text 4101|differ: the code\.
executable|flip .rodata 0|differ: the data\.
executable|flip .data 0|differ: the data\.
executable|flip .makoto.objects 0|differ: the digests of the objects\.
executable|flip .symtab 40|differ: the symbols\.
executable|flip .strtab 9|differ: the symbols\.
executable|flip .comment 3|differ: the symbols\.
executable|flip header 24|differ: the headers\.
executable|flip segments 4|differ: the headers\.
executable|flip segments 60|differ: the headers\.
executable|flip sections 70|differ: the headers\.
executable|grow .bss 16|differ: the headers\.
executable|rename mk_entry mk_entr|differ: the symbols\.
executable|cut 1|bytes instead of
executable|cut 20000|bytes instead of
executable|extend 1|bytes instead of
program.o|flip .text 0|the code
program.o|flip .rodata 0|the data
program.o|flip header 18|not an object for this processor\|cannot read
program.o|flip header 16|not an object for this processor\|cannot read
program.o|flip .symtab 30|.
program.o|grow .bss 16|refused
program.o|grow .bss 65536|refused
program.o|type .rodata 14|has the section .rodata INIT_ARRAY A, which sections.txt does not list
program.o|type .rodata 16|has the section .rodata PREINIT_ARRAY A, which sections.txt does not list
program.o|flags .rodata 3|has the section .rodata PROGBITS WA, which sections.txt does not list
program.o|flags .text 7|has the section .text PROGBITS WAX, which sections.txt does not list
program.o|flags .note.GNU-stack 4|has the section .note.GNU-stack PROGBITS X, which sections.txt does not list
program.o|rename mk_print_bytes mk_eprint_byte|imports mk_eprint_byte, which programs.txt does not list
program.o|rename mk_print_bytes mk_println|the code
program.o|rename free exit|imports exit, which programs.txt does not list
program.o|rename mk_entry mk_entr|defines the external symbols mk_entr instead
program.o|symbol mk_entry 34|defines the external symbols mk_entry instead
program.o|symbol mk_entry 17|defines the external symbols mk_entry instead
program.o|symbol mk_entry 2|.
program.o|symbol mk_f0 18|defines the external symbols mk_entry mk_f0 instead
program.o|symbol mk_f0 10|has symbols of an unknown form
program.o|symbol mk_g0 6|has symbols of an unknown form
program.o|symbol free 32|has symbols of an unknown form
program.o|add system|imports system, which programs.txt does not list
program.o|add mk_read_byte|refused
program.o|remove free|.
program.o|remove mk_print_bytes|.
program.o|extend 1|the digests of the objects
program.o|cut 40|.
runtime.o|flip .text 0|the code
runtime.o|flip .rodata.str1.1 0|the data
runtime.o|rename printf putw|imports putw, which imports.txt does not list
runtime.o|rename exit abs|imports abs, which imports.txt does not list
runtime.o|add system|imports system, which imports.txt does not list
runtime.o|remove putchar|does not import putchar, which imports.txt lists
runtime.o|extend 1|the digests of the objects
runtime.o|relocation 0 symbol|.
runtime.o|relocation 0 type|.
runtime.o|relocation 0 addend|.
LIST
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
# The first relocation of the runtime is the page of stderr. The type for
# it that skips the check of the distance gives the same code, so only the
# digests show this change.
grep -q '^ok rest runtime.o|relocation 0 type' "$work/log" ||
    { echo 'FAIL: no changed relocation leaves the linked code as it was'; exit 1; }
awk '{ n[$2]++ } END { printf "%d changes are refused: %d do not link, %d show in code or data, %d only in digests, headers, symbols or size\n", NR, n["link"], n["bytes"], n["rest"] }' "$work/log"
