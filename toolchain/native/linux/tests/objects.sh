#!/bin/sh
# Check ELF objects on their own: every field of a small one, as LLVM reads
# it, and the contents of larger ones against their Mach-O objects.
#   sh objects.sh MACOS LINUX SAME SYSROOT WORK
# MACOS and LINUX are the two builds of the backend. SAME is same.c, built.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
arm64=$here/../../arm64/tests
macos=$1 linux=$2 same=$3 sysroot=$4 work=$5
mkdir -p "$work"
"$linux" < "$arm64/object.flow" > "$work/object.o"
"$sysroot/bin/llvm-readelf" --all --wide "$work/object.o" | sed 's/ *$//' > "$work/object.got"
diff "$here/object.expected" "$work/object.got"
# The table of sections is the end of the file.
end=$(awk '/Start of section headers:/ { print $5 + 9 * 64 }' "$work/object.got")
[ "$end" -eq "$(wc -c < "$work/object.o")" ] || { echo 'the file does not end with the table of sections'; exit 1; }
awk -v sizes='1 512 513 4095 4096 4097 4098' -f "$arm64/frames.awk" > "$work/frames.flow"
for part in memory blocks calls faults; do awk -v part="$part" -f "$arm64/cases.awk" > "$work/$part.flow"; done
awk -v dir="$work" -f "$arm64/operators.awk"
for name in control calls output functions; do cp "$arm64/programs/$name.flow" "$work/$name.program.flow"; done
printf 'flow 2\nfunc 0 main 0 void\nregs -\nslots -\nblock 0\nret -\nendfunc\nentry 0\nend\n' > "$work/least.flow"
# Frames that nothing uses, of every kind up to 1 GiB.
{
    echo 'flow 2'
    n=0
    for size in 16 4064 4080 4096 4112 8176 8192 12288 16368 16384 16400 20480 32768 40000 1000000 268431360 268435456 1073741824; do
        printf 'func %d frame 0 void\nregs -\nslots %d\nblock 0\nret -\nendfunc\n' "$n" "$size"
        n=$((n + 1))
    done
    printf 'entry 0\nend\n'
} > "$work/large.flow"
total=0
for name in frames large memory blocks calls faults sweep control.program calls.program output.program functions.program least; do
    for part in macos linux; do
        eval "backend=\$$part"
        "$backend" < "$work/$name.flow" > "$work/$name.$part"
    done
    "$same" "$work/$name.macos" "$work/$name.linux" > "$work/verdict" || { echo "$name: $(cat "$work/verdict")"; exit 1; }
    total=$((total + $(awk '{ print $1 }' "$work/verdict")))
done
echo "the fields of an object are as expected, and $total functions agree with their Mach-O objects"
