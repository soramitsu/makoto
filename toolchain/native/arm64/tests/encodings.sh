#!/bin/sh
# Check the instruction encodings against the system disassembler, and the
# structure of an object against the system tools.
#   sh encodings.sh SEED BACKEND WORK
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 backend=$2 work=$3
modules=${SOURCE:-$here/..}
mkdir -p "$work/source"
cd "$work"
cp "$here/encodings.mkt" source
for name in flow check encode generate object; do cp "$modules/$name.mkt" source; done

listing() { otool -tv "$1" | awk -F '\t' '/^[0-9a-f]+\t/ { sub(/ ;.*/, ""); print $2 ($3 == "" ? "" : " " $3) }'; }

SOURCE=$work/source MAIN=encodings MODULES='flow check encode generate object' \
    sh "$here/../build.sh" tool "$seed" encodings
./encodings > encodings.o < /dev/null
listing encodings.o > encodings.got
diff "$here/encodings.expected" encodings.got

# Fields out of range stop the program.
invalid=0
for letter in A B C D E F G H I J K L M N O P Q R S T U V W X Y Z; do
    status=0
    printf '%s' "$letter" | ./encodings > invalid.got 2> invalid.got2 || status=$?
    [ "$status" -eq 101 ] && [ ! -s invalid.got ] || { echo "invalid instruction $letter: status $status, $(cat invalid.got)"; exit 1; }
    invalid=$((invalid + 1))
done

# Every shape of instruction in generated code is one of the listing, and
# no register is outside the backend's set.
awk -v dir="$work" -f "$here/operators.awk"
awk -v sizes='1 512 513 4097' -f "$here/frames.awk" > frames.flow
for part in memory blocks calls faults; do awk -v part="$part" -f "$here/cases.awk" > "$part.flow"; done
for name in control calls output; do cp "$here/programs/$name.flow" "$name.program.flow"; done
shapes() { awk '{
    if ($1 == "b" || $1 == "bl" || $1 ~ /^b\./) $2 = "L"
    if ($1 == "cbz" || $1 == "cbnz") $3 = "L"
    if ($1 == "adrp") $3 = "P"
    gsub(/#-?(0x)?[0-9a-f]+/, "I"); gsub(/[xw]zr/, "Z"); gsub(/x[0-9]+/, "X"); gsub(/w[0-9]+/, "W"); gsub(/q[0-9]+/, "Q")
    print }' "$@" | sort -u; }
shapes encodings.got > known
for name in sweep frames memory blocks calls faults control.program calls.program output.program; do
    "$backend" < "$name.flow" > "$name.o"
    listing "$name.o"
done > all.text
shapes all.text > used
comm -23 used known > unknown
[ ! -s unknown ] || { echo 'instruction forms missing from encodings.mkt:'; head unknown; exit 1; }
sed 's/0x[0-9a-f]*//g' all.text | grep -oE '\b[xwqvdsbh][0-9]+' | sed 's/^w/x/' | sort -u | tr '\n' ' ' > registers
[ "$(cat registers)" = 'q0 q1 x0 x1 x10 x11 x12 x13 x14 x15 x16 x17 x2 x29 x3 x30 x4 x5 x6 x7 x8 x9 ' ] ||
    { echo 'unexpected registers:'; cut -c1-200 registers; exit 1; }

# The first store below a new stack page must be in that page. Otherwise a
# large frame could step over the guard page. This frame has two pages of
# 16 KiB and 4 KiB and 16 bytes more.
probe() { printf 'flow 2\nfunc 0 main 0 void\nregs -\nslots %s\nblock 0\nret -\nendfunc\nentry 0\nend\n' "$1"; }
probe 36880 | "$backend" > probe.o
listing probe.o | sed -n 1,13p | diff - /dev/fd/3 3<<'E'
stp x29, x30, [sp, #-0x10]!
mov x29, sp
mov x17, #0x2
sub sp, sp, #0x4, lsl #12
str xzr, [sp]
subs x17, x17, #0x1
b.ne 0xc
sub sp, sp, #0x1, lsl #12
sub sp, sp, #0x10
str xzr, [sp]
mov sp, x29
ldp x29, x30, [sp], #0x10
ret
E
# The rest of a frame of whole pages needs no store, nor does a small one.
probe 16384 | "$backend" > probe.o
listing probe.o | sed -n 3,8p | tr '\n' ';' > probe.got
[ "$(cat probe.got)" = 'mov x17, #0x1;sub sp, sp, #0x4, lsl #12;str xzr, [sp];subs x17, x17, #0x1;b.ne 0xc;mov sp, x29;' ] ||
    { echo "a frame of one page: $(cat probe.got)"; exit 1; }
probe 16368 | "$backend" > probe.o
listing probe.o | sed -n 3,5p | tr '\n' ';' > probe.got
[ "$(cat probe.got)" = 'sub sp, sp, #0x3, lsl #12;sub sp, sp, #0xff0;mov sp, x29;' ] ||
    { echo "a frame below one page: $(cat probe.got)"; exit 1; }

# Every field of a small object, as the system tools read it.
"$backend" < "$here/object.flow" > object.o
{
    nm -mn object.o
    otool -rv object.o
    otool -hlv object.o
    otool -s __TEXT __const object.o
} | awk '{ $1 = $1; print }' > object.got
diff "$here/object.expected" object.got
# The string table is the end of the file.
awk '$1 == "stroff" { at = $2 } $1 == "strsize" { print at + $2 }' object.got > end
[ "$(cat end)" -eq "$(wc -c < object.o)" ] || { echo 'the file does not end with the string table'; exit 1; }
echo "$(wc -l < "$here/encodings.expected" | tr -d ' ') encodings, $invalid invalid ones stop, $(wc -l < used | tr -d ' ') instruction forms in use, object layout as expected"
