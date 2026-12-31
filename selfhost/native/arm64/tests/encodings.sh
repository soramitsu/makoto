#!/bin/sh
# Check the instruction encodings against the system disassembler, and the
# structure of an object against the system tools and std::macho.
#   sh encodings.sh SEED BACKEND WORK
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 backend=$2 work=$3
mkdir -p "$work/source"
cd "$work"
cp "$here/encodings.mkt" "$here/inspect.mkt" "${SOURCE:-$here/..}/encode.mkt" "${SOURCE:-$here/..}/object.mkt" source

listing() { otool -tv "$1" | awk -F '\t' '/^[0-9a-f]+\t/ { sub(/ ;.*/, ""); print $2 ($3 == "" ? "" : " " $3) }'; }

SOURCE=$work/source MAIN=encodings MODULES='encode object' sh "$here/../build.sh" tool "$seed" encodings
./encodings > encodings.o
listing encodings.o > encodings.got
diff "$here/encodings.expected" encodings.got

# Every shape of instruction in generated code is one of the listing, and
# no register is outside the backend's set.
awk -v dir="$work" -f "$here/operators.awk"
awk -v sizes='1 512 513 4097' -f "$here/frames.awk" > frames.flow
cp "$here/programs/control.flow" "$here/programs/calls.flow" "$here/programs/output.flow" .
shapes() { awk '{
    if ($1 == "b" || $1 == "bl" || $1 ~ /^b\./) $2 = "L"
    if ($1 == "adrp") $3 = "P"
    gsub(/#(0x)?[0-9a-f]+/, "I"); gsub(/[xw]zr/, "Z"); gsub(/x[0-9]+/, "X"); gsub(/w[0-9]+/, "W")
    print }' "$@" | sort -u; }
shapes encodings.got > known
for name in sweep frames control calls output; do
    "$backend" < "$name.flow" > "$name.o"
    listing "$name.o" > "$name.text"
done
cat sweep.text frames.text control.text calls.text output.text > all.text
shapes all.text > used
comm -23 used known > unknown
[ ! -s unknown ] || { echo 'instruction forms missing from encodings.mkt:'; head unknown; exit 1; }
sed 's/0x[0-9a-f]*//g' all.text | grep -oE '[xw][0-9]+' | sort -u | tr '\n' ' ' > registers
[ "$(cat registers)" = 'w11 w9 x0 x1 x10 x11 x12 x17 x2 x29 x3 x30 x4 x5 x6 x7 x9 ' ] || { echo 'unexpected registers:'; cut -c1-200 registers; exit 1; }

# The first store below a new stack page must be in that page. Otherwise a
# large frame could step over the guard page. 1025 slots take two pages
# and 16 bytes.
{ printf 'flow 1\nfunc 0 main 0 void\nregs'; i=0
  while [ "$i" -lt 1025 ]; do printf ' u8'; i=$((i + 1)); done
  printf '\nblock 0\nret -\nendfunc\nentry 0\nend\n'; } > probe.flow
"$backend" < probe.flow > probe.o
listing probe.o | sed -n 1,13p | diff - /dev/fd/3 3<<'E'
sub sp, sp, #0x10
stp x29, x30, [sp]
mov x29, sp
mov x17, #0x2
sub sp, sp, #0x1, lsl #12
str xzr, [sp]
subs x17, x17, #0x1
b.ne 0x10
sub sp, sp, #0x10
mov sp, x29
ldp x29, x30, [sp]
add sp, sp, #0x10
ret
E

# The layout of a small object. The first function has 11 instructions,
# the second 18 and the entry point 9. An empty data item has one byte.
cat > small.flow <<'F'
flow 1
data 0 6869
data 1 -
func 0 f 0 u8
regs u8
block 0
const 0 3
ret 0
endfunc
func 1 main 0 void
regs u8
block 0
str 0
str 1
call 0 0
ret -
endfunc
entry 1
end
F
"$backend" < small.flow > small.o
cat > small.expected <<'E'
section 0 152 0 8 2147484672
section 152 3 0 0 0 hi@
symbol _mk_f0 14 1 0
symbol _mk_f1 14 1 44
symbol _mk_d0 14 2 152
symbol _mk_d1 14 2 154
symbol _mk_entry 15 1 116
symbol _mk_print_int 1 0 0
symbol _mk_print_uint 1 0 0
symbol _mk_print_bool 1 0 0
symbol _mk_println 1 0 0
symbol _mk_print_str 1 0 0
symbol _mk_fault 1 0 0
true
E
SOURCE=$work/source MAIN=inspect MODULES=' ' STD='byte_fields macho' sh "$here/../build.sh" tool "$seed" inspect
./inspect < small.o | tr '\0' '@' | diff small.expected -
nm -m small.o | awk '{ $1 = $1; print }' > small.nm
cat > small.nm.expected <<'E'
0000000000000000 (__TEXT,__text) non-external _mk_f0
000000000000002c (__TEXT,__text) non-external _mk_f1
0000000000000074 (__TEXT,__text) external _mk_entry
0000000000000098 (__TEXT,__const) non-external _mk_d0
000000000000009a (__TEXT,__const) non-external _mk_d1
E
nm -mn small.o | grep -v undefined | awk '{ $1 = $1; print }' | diff small.nm.expected -
nm -u small.o | sort > small.undefined
printf '_mk_fault\n_mk_print_bool\n_mk_print_int\n_mk_print_str\n_mk_print_uint\n_mk_println\n' | diff - small.undefined
otool -rv small.o | awk 'NF == 7 && $1 ~ /^[0-9a-f]+$/ { print $1, $2, $3, $4, $5, $7 }' > small.relocations
diff - small.relocations <<'E'
0000003c True long True PAGE21 _mk_d0
00000040 False long True PAGOF12 _mk_d0
00000048 True long True BR26 _mk_print_str
0000004c True long True PAGE21 _mk_d1
00000050 False long True PAGOF12 _mk_d1
00000058 True long True BR26 _mk_print_str
0000005c True long True BR26 _mk_f0
00000080 True long True BR26 _mk_f1
E
otool -hlv small.o > small.commands
for fact in 'MH_MAGIC_64 +ARM64 +ALL .* OBJECT +4 +360 SUBSECTIONS_VIA_SYMBOLS' '^ platform MACOS$' '^ +minos 11\.0$' \
    '^ +align 2\^2 \(4\)$' '^ +ilocalsym 0$' '^ +nlocalsym 4$' '^ +iextdefsym 4$' '^ +nextdefsym 1$' \
    '^ +iundefsym 5$' '^ +nundefsym 6$' '^attributes PURE_INSTRUCTIONS SOME_INSTRUCTIONS$'; do
    grep -qE "$fact" small.commands || { echo "missing from otool -hl: $fact"; exit 1; }
done
echo "$(wc -l < "$here/encodings.expected" | tr -d ' ') encodings, $(wc -l < used | tr -d ' ') instruction forms in use, object layout as expected"
