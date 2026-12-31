#!/bin/sh
# Check that invalid Flow is refused with the right message and line, and
# that unusual valid programs are accepted. One process checks most of the
# programs. The backend itself gets one of each stage that can refuse, to
# check its status and output.
#   sh refusals.sh SEED BACKEND WORK
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 backend=$2 work=$3
modules=${SOURCE:-$here/..}
mkdir -p "$work/source"
cd "$work"
cp "$here/refusals.mkt" source
for name in flow check encode generate object elf backend; do cp "$modules/$name.mkt" source; done
SOURCE=$work/source MAIN=refusals sh "$here/../build.sh" tool "$seed" checker

# Collect programs in one file, each after a byte 1, and what to expect.
exec 3> programs 4> expected
expect() {
    if [ -n "$1" ]; then printf 'arm64: %s\n' "$1" >&4; else echo ok >&4; fi
    printf '\001' >&3
}

# A program on standard input. The message is empty for a valid one.
check() { expect "$1"; cat >&3; }

# A program with one function around the given registers and body lines.
# There are the slots of $slots, the data item 0 with two bytes and the
# global 0 with three. The body starts at line 9.
slots=-
body() {
    message=$1 types=$2
    shift 2
    expect "$message"
    printf 'flow 2\ndata 0 6162\nglobal 0 3\nfunc 0 main 0 void\nregs %s\nslots %s\nblock 0\nat 1\n' "$types" "$slots" >&3
    printf '%s\n' "$@" endfunc 'entry 0' end >&3
}

# A complete program, given as lines.
text() {
    message=$1
    shift
    expect "$message"
    printf '%s\n' "$@" >&3
}

body '' - 'ret -'

# The framing of the file. Flow 1 and later versions are refused.
printf '' | check 'line 1: expected flow 2'
text 'line 1: expected flow 2' ''
text 'line 1: expected flow 2' ' flow 2'
text 'line 1: expected flow 2' 'Flow 2'
text 'line 1: missing field' 'flow'
for version in 1 3 02 22 ' 2' two ''; do text 'line 1: unsupported version of Flow' "flow $version"; done
text 'line 1: expected the end of the line' 'flow 2 '
printf 'flow 2\r\nend\r\n' | check 'line 1: unsupported version of Flow'
printf 'flow 2' | check 'line 1: expected the end of the line'
text 'line 2: expected func or entry' 'flow 2' ''
text 'line 2: expected func or entry' 'flow 2' '# comment'
text 'line 2: expected func or entry' 'flow 2' ' data 0 -'
text 'line 2: expected func or entry' 'flow 2' 'end'
text 'line 2: no such entry function' 'flow 2' 'entry 0' 'end'
text 'line 3: expected end' 'flow 2' 'entry 0' 'entry 0'
text 'line 4: text after end' 'flow 2' 'entry 0' 'end' ''
text 'line 4: text after end' 'flow 2' 'entry 0' 'end' 'end'
printf 'flow 2\nentry 0\nend' | check 'line 3: expected the end of the line'

# Data items.
text 'line 2: numbers must be dense and in order' 'flow 2' 'data 1 -'
text 'line 3: numbers must be dense and in order' 'flow 2' 'data 0 -' 'data 0 -'
text 'line 2: expected a decimal number without leading zeros' 'flow 2' 'data 00 -'
text 'line 2: expected a decimal number without leading zeros' 'flow 2' 'data x -'
text 'line 2: missing field' 'flow 2' 'data 0'
for hex in '' 6 666 6G A0 0x00 '--'; do
    text 'line 2: expected pairs of hex digits' 'flow 2' "data 0 $hex"
done
text 'line 2: expected the end of the line' 'flow 2' 'data 0 00 00'
text 'line 8: expected func or entry' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots -' 'block 0' 'ret -' 'endfunc' 'data 0 -'

# Globals.
text 'line 2: numbers must be dense and in order' 'flow 2' 'global 1 8'
text 'line 3: numbers must be dense and in order' 'flow 2' 'global 0 8' 'global 0 8'
text 'line 2: missing field' 'flow 2' 'global 0'
text 'line 2: expected a positive number' 'flow 2' 'global 0 0'
text 'line 2: expected a decimal number without leading zeros' 'flow 2' 'global 0 08'
text 'line 2: expected a decimal number without leading zeros' 'flow 2' 'global 0 -'
text 'line 2: expected the end of the line' 'flow 2' 'global 0 8 8'
text 'line 2: the limit of 2 GiB for one slot or global is exceeded' 'flow 2' 'global 0 2147483648'
text 'line 2: the limit of 2 GiB for one slot or global is exceeded' 'flow 2' 'global 0 18446744073709551615'
text 'line 2: number out of range' 'flow 2' 'global 0 18446744073709551616'
text 'line 2: the limit of 2 GiB for all globals is exceeded' 'flow 2' 'global 0 2147483647'
text 'line 3: the limit of 2 GiB for all globals is exceeded' 'flow 2' 'global 0 2147483600' 'global 1 33'
text 'line 4: expected func or entry' 'flow 2' 'global 0 2147483600' 'global 1 32' 'data 0 -'
text 'line 8: expected func or entry' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots -' 'block 0' 'ret -' 'endfunc' 'global 0 8'

# Function headers.
text 'line 2: numbers must be dense and in order' 'flow 2' 'func 1 f 0 void'
for name in '' 0f f-g f.g 'f$' 'f(' 'é'; do
    text 'line 2: invalid function name' 'flow 2' "func 0 $name 0 void"
done
text 'line 2: missing field' 'flow 2' 'func 0 f'
text 'line 2: missing field' 'flow 2' 'func 0 f 0'
text 'line 2: more than 64 parameters' 'flow 2' 'func 0 f 65 void'
text 'line 2: number out of range' 'flow 2' 'func 0 f 4294967296 void'
text 'line 2: number out of range' 'flow 2' 'func 0 f 99999999999999999999999 void'
for type in usize isize u128 i128 U8 int '' u8u8 'u8,' slot; do
    text 'line 2: unknown type' 'flow 2' "func 0 f 0 $type"
    text 'line 3: unknown type' 'flow 2' 'func 0 f 0 void' "regs u8 $type"
done
printf 'flow 2\nfunc 0 f 0 u8\0\n' | check 'line 2: unknown type'
text 'line 2: expected the end of the line' 'flow 2' 'func 0 f 0 void u8'
text 'line 3: expected regs' 'flow 2' 'func 0 f 0 void' 'block 0'
text 'line 3: missing field' 'flow 2' 'func 0 f 0 void' 'regs'
text 'line 3: a register cannot be void' 'flow 2' 'func 0 f 0 void' 'regs void'
text 'line 3: expected the end of the line' 'flow 2' 'func 0 f 0 void' 'regs - u8'
text 'line 3: fewer registers than parameters' 'flow 2' 'func 0 f 2 void' 'regs u8'
text 'line 3: fewer registers than parameters' 'flow 2' 'func 0 f 1 void' 'regs -'
text 'line 4: expected slots' 'flow 2' 'func 0 f 0 void' 'regs -' 'block 0'
text 'line 4: missing field' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots'
text 'line 4: expected the end of the line' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots - 8'
text 'line 4: expected a positive number' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots 8 0'
for size in '' ' ' '8 ' 08 x 8-; do
    text 'line 4: expected a decimal number without leading zeros' 'flow 2' 'func 0 f 0 void' 'regs -' "slots $size"
done
text 'line 4: the limit of 2 GiB for one slot or global is exceeded' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots 8 2147483648'

# The size of a frame: slots, eight bytes for every register, and what
# calls pass on the stack.
frame() {
    message=$1 types=$2 slots=$3
    shift 3
    text "$message" 'flow 2' 'func 0 main 0 void' "regs $types" "slots $slots" 'block 0' "$@" 'ret -' endfunc 'entry 0' end
}
large='line 2: the limit of 2 GiB for one frame is exceeded'
frame '' - '2147483600 32'
frame "$large" - 2147483647
frame "$large" - '2147483600 33'
frame "$large" - '2000000000 2000000000 2000000000'
frame '' 'u8 u8' '2147483600 16'
frame "$large" 'u8 u8' '2147483600 17'
frame "$large" 'u8 u8 u8' '2147483600 16'
slots=-

# Blocks.
text 'line 5: expected block 0' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots -' 'endfunc'
text 'line 5: expected block 0' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots -' 'ret -'
text 'line 5: numbers must be dense and in order' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots -' 'block 1'
body 'line 10: numbers must be dense and in order' - 'trap assertion' 'block 2' 'trap assertion'
body 'line 10: expected block or endfunc' - 'trap assertion' 'trap assertion'
body 'line 10: expected block or endfunc' - 'trap assertion' ''
body 'line 9: block has no terminator' - 'block 1'
body 'line 10: block has no terminator' - 'rt - println' 'block 1' 'trap assertion'
body 'line 10: block has no terminator' - 'rt - println'
body 'line 9: unknown instruction' - ''
body 'line 9: unknown instruction' - ' trap bounds'
body 'line 9: unknown instruction' - '# comment'
body 'line 9: expected the end of the line' - 'trap bounds '
body 'line 9: expected the end of the line' - 'ret - 0'
body 'line 9: expected the end of the line' u8 'const 0 1 2'

# Positions.
body 'line 9: missing field' - at
body 'line 9: expected a decimal number without leading zeros' - 'at -'
body 'line 9: expected the end of the line' - 'at 1 1'
body 'line 9: the limit of 4 GiB for positions is exceeded' - 'at 4294967296'
body '' - 'at 0' 'at 4294967295' 'trap bounds'
# An instruction that can fault needs one in its own block. The others do
# not.
unplaced() {
    message=$1 types=$2
    shift 2
    text "$message" 'flow 2' 'func 0 main 0 void' "regs $types" 'slots 8' 'block 0' 'at 1' 'jump 1' 'block 1' "$@" 'ret -' endfunc 'entry 0' end
}
missing='an instruction that can fault needs an at before it in its block'
for op in add sub mul div rem shl shr shlw; do unplaced "line 10: $missing" u32 'const 0 1' "$op 0 0 0"; done
unplaced "line 10: $missing" i8 'const 0 1' 'neg 0 0'
unplaced "line 10: $missing" 'u8 i8' 'const 0 1' 'cast 1 0'
unplaced "line 10: $missing" 'u8 u64' 'const 0 1' 'cast 1 0'
unplaced "line 10: $missing" u64 'const 0 1' 'bounds 0 0'
unplaced "line 10: $missing" bool 'const 0 1' 'check 0 bounds'
unplaced "line 9: $missing" - 'trap bounds'
unplaced '' 'u32 bool ptr u64 u64' 'const 0 1' 'addw 0 0 0' 'subw 0 0 0' 'mulw 0 0 0' 'and 0 0 0' 'not 0 0' 'lt 1 0 0' 'castw 3 0' \
    'addr 2 slot 0 0' 'offset 2 2 0' 'index 2 2 3 1' 'zero 2 8' 'load 4 2 0' 'store 2 0 0' 'copy 2 2 8' 'rt - print_uint 4'

# Fault classes.
for class in '' none Bounds bound boundss div-zero 1 0 out_of_memory termination_; do
    body 'line 9: unknown fault class' - "trap $class"
    body 'line 10: unknown fault class' bool 'const 0 1' "check 0 $class"
done
body 'line 9: missing field' - trap
body 'line 10: missing field' bool 'const 0 1' 'check 0'
for class in bounds overflow div_zero shift unreachable variant precondition postcondition invariant termination assertion; do
    body '' bool 'const 0 1' "check 0 $class" "trap $class"
done
body 'line 9: expected the end of the line' - 'trap bounds 1'
body 'line 10: expected the end of the line' bool 'const 0 1' 'check 0 bounds 1'

# Fields of instructions.
for name in shrw divw remw negw Add usub 'add,'; do
    body 'line 9: unknown instruction' u8 "$name 0 0 0"
done
for name in fault print_str '' Println printlns none; do body 'line 9: unknown runtime function' - "rt - $name"; done
body 'line 9: missing field' - 'rt'
body 'line 9: missing field' - 'rt -'
body 'line 9: expected a decimal number without leading zeros' - 'rt println'
body 'line 9: wrong number of arguments' i64 'rt - print_int'
body 'line 10: wrong number of arguments' i64 'const 0 0' 'rt - print_int 0 0'
body 'line 10: wrong number of arguments' i64 'const 0 0' 'rt - println 0'
body 'line 10: wrong number of arguments' i64 'const 0 0' 'rt 0 read_byte 0'
body 'line 9: destination does not match the result' - 'rt - read_byte'
body 'line 9: destination does not match the result' u64 'rt 0 read_byte'
body 'line 9: destination does not match the result' u8 'rt 0 println'
body '' i64 'rt 0 read_byte' 'ret -'
body 'line 9: no such data item' - 'str 1'
body 'line 10: missing field' u8 'const 0 0' 'add 0 0'
body 'line 9: missing field' u8 'not 0'
body 'line 10: expected the end of the line' u8 'const 0 0' 'not 0 0 0'
body 'line 10: expected the end of the line' u8 'const 0 0' 'add 0 0 0 0'
body 'line 9: no such register' u8 'move 0 1'
body 'line 9: no such register' u8 'move 1 0'
body 'line 9: no such register' - 'const 0 0'
body 'line 9: expected a decimal number without leading zeros' u8 'move 00 0'
body 'line 9: expected a decimal number without leading zeros' u8 'move 0  0'
body 'line 9: expected a decimal number without leading zeros' u8 'move 0 +0'
body 'line 9: expected a decimal number without leading zeros' u8 'move 0 r0'
body 'line 9: expected a decimal number without leading zeros' u8 'add - 0 0'
printf 'flow 2\nfunc 0 f 0 void\nregs u8\nslots -\nblock 0\nmove\t0\t0\n' | check 'line 6: unknown instruction'

# Constants are in range and have one spelling.
range() {
    type=$1
    shift
    for value in "$@"; do body 'line 9: number out of range' "$type" "const 0 $value"; done
}
range bool 2 10
range u8 256 260 1000
range u16 65536
range u32 4294967296
range u64 18446744073709551616 99999999999999999999
range i8 128 -129
range i16 32768 -32769
range i32 2147483648 -2147483649
range i64 9223372036854775808 -9223372036854775809
body 'line 9: negative zero' i8 'const 0 -0'
for value in '' - 01 -01 0x1 1e2 +1 --1 true 1.0; do
    body 'line 9: expected a decimal number without leading zeros' i32 "const 0 $value"
done
body 'line 9: expected a decimal number without leading zeros' u32 'const 0 -1'
body 'line 9: expected a decimal number without leading zeros' bool 'const 0 -1'
body '' 'bool u8 u16 u32 u64 i8 i16 i32 i64 i8 i16 i32 i64' 'const 0 1' 'const 1 255' 'const 2 65535' \
    'const 3 4294967295' 'const 4 18446744073709551615' 'const 5 127' 'const 6 32767' 'const 7 2147483647' \
    'const 8 9223372036854775807' 'const 9 -128' 'const 10 -32768' 'const 11 -2147483648' \
    'const 12 -9223372036854775808' 'ret -'

# Every operation refuses a wrong type in every position. There is one
# register of each type: bool, the unsigned types, the signed ones, ptr.
wrong='line 19: operand of the wrong type'
typing() {
    body "$1" 'bool u8 u16 u32 u64 i8 i16 i32 i64 ptr' 'const 0 0' 'const 1 0' 'const 2 0' 'const 3 0' 'const 4 0' \
        'const 5 0' 'const 6 0' 'const 7 0' 'const 8 0' 'const 9 0' "$2" 'ret -'
}
every='0 1 2 3 4 5 6 7 8 9'
for d in $every; do for a in $every; do
    same=$wrong; [ "$d" -ne "$a" ] || same=
    typing "$same" "move $d $a"
    complement=$same; [ "$d" -ne 9 ] || complement=$wrong
    typing "$complement" "not $d $a"
    negation=$complement; [ "$d" -ge 5 ] || negation=$wrong
    typing "$negation" "neg $d $a"
    conversion=; [ "$d" -ne 0 ] && [ "$d" -ne 9 ] && [ "$a" -ne 9 ] || conversion=$wrong
    typing "$conversion" "cast $d $a"
    typing "$conversion" "castw $d $a"
done; done
for t in 0 1 8 9; do for u in 0 1 5 8 9; do
    integers=$wrong; [ "$t" -ne "$u" ] || [ "$t" -eq 0 ] || [ "$t" -eq 9 ] || integers=
    bits=$wrong; [ "$t" -ne "$u" ] || [ "$t" -eq 9 ] || bits=
    equal=$wrong; [ "$t" -ne "$u" ] || equal=
    for name in add sub mul addw subw mulw div rem and or xor; do
        expected=$integers
        case $name in and | or | xor) expected=$bits ;; esac
        typing "$expected" "$name $u $t $t"
        typing "$expected" "$name $t $u $t"
        typing "$expected" "$name $t $t $u"
    done
    for name in eq ne lt le gt ge; do
        expected=$integers
        case $name in eq | ne) expected=$equal ;; esac
        typing "$expected" "$name 0 $t $u"
    done
done; done
for name in shl shr shlw; do
    typing '' "$name 5 5 3"
    typing "$wrong" "$name 5 1 3"
    typing "$wrong" "$name 5 5 5"
    typing "$wrong" "$name 5 5 4"
    typing "$wrong" "$name 0 0 3"
    typing "$wrong" "$name 9 9 3"
done
for name in eq ne lt le gt ge; do typing "$wrong" "$name 1 1 1"; done
for t in $every; do
    pointer=$wrong length=$wrong condition=$wrong
    case $t in 9) pointer= ;; 4) length= ;; 0) condition= ;; esac
    typing "$pointer" "addr $t data 0 0"
    typing "$pointer" "addr $t global 0 0"
    typing "$pointer" "offset $t 9 0"
    typing "$pointer" "offset 9 $t 0"
    typing "$pointer" "index $t 9 4 1"
    typing "$pointer" "index 9 $t 4 1"
    typing "$length" "index 9 9 $t 1"
    typing '' "load $t 9 0"
    typing "$pointer" "load 4 $t 0"
    typing '' "store 9 0 $t"
    typing "$pointer" "store $t 0 4"
    typing "$pointer" "zero $t 1"
    typing "$pointer" "copy $t 9 1"
    typing "$pointer" "copy 9 $t 1"
    typing "$length" "bounds $t 4"
    typing "$length" "bounds 4 $t"
    typing "$condition" "check $t bounds"
done
# The arguments of the runtime functions, and their results.
argument='line 19: argument of the wrong type' destination='line 19: destination does not match the result'
for t in $every; do
    pointer=$argument length=$argument bool=$argument int=$argument to=$destination byte=$destination
    case $t in 9) pointer= to= ;; 4) length= ;; 0) bool= ;; 8) int= byte= ;; esac
    typing "$int" "rt - print_int $t"
    typing "$length" "rt - print_uint $t"
    typing "$bool" "rt - print_bool $t"
    for name in print_bytes eprint_bytes; do
        typing "$pointer" "rt - $name $t 4"
        typing "$length" "rt - $name 9 $t"
    done
    typing "$byte" "rt $t read_byte"
    typing "$pointer" "rt 9 realloc $t 4"
    typing "$length" "rt 9 realloc 9 $t"
    typing "$to" "rt $t realloc 9 4"
    typing "$pointer" "rt - free $t"
    for name in memcpy memmove; do
        typing "$pointer" "rt - $name $t 9 4"
        typing "$pointer" "rt - $name 9 $t 4"
        typing "$length" "rt - $name 9 9 $t"
    done
done
typing "$destination" 'rt - realloc 9 4'
typing "$destination" 'rt 9 free 9'
typing "$destination" 'rt 9 memcpy 9 9 4'
typing 'line 19: wrong number of arguments' 'rt - memcpy 9 9'
typing 'line 19: wrong number of arguments' 'rt - free'

# Items, offsets and sizes. The slots have 5 and 16 bytes, the data item 2
# and the global 3.
slots='5 16'
for offset in 0 4 5; do body '' ptr "addr 0 slot 0 $offset" 'ret -'; done
body 'line 9: offset beyond the end of the item' ptr 'addr 0 slot 0 6'
body '' ptr 'addr 0 slot 1 16' 'ret -'
body 'line 9: offset beyond the end of the item' ptr 'addr 0 slot 1 17'
body '' ptr 'addr 0 data 0 2' 'ret -'
body 'line 9: offset beyond the end of the item' ptr 'addr 0 data 0 3'
body '' ptr 'addr 0 global 0 3' 'ret -'
body 'line 9: offset beyond the end of the item' ptr 'addr 0 global 0 4'
body 'line 9: number out of range' ptr 'addr 0 slot 0 4294967296'
body 'line 9: no such slot' ptr 'addr 0 slot 2 0'
body 'line 9: no such data item' ptr 'addr 0 data 1 0'
body 'line 9: no such global' ptr 'addr 0 global 1 0'
for item in '' slots Slot regs func; do body 'line 9: expected slot, global or data' ptr "addr 0 $item 0 0"; done
body 'line 9: missing field' ptr 'addr 0 slot 0'
body 'line 9: missing field' ptr 'addr 0'
slots=-
body 'line 9: no such slot' ptr 'addr 0 slot 0 0'
for op in 'offset 0 0' 'load 1 0'; do
    body '' 'ptr u64' 'const 0 0' "$op 2147483647" 'ret -'
    body 'line 10: number out of range' 'ptr u64' 'const 0 0' "$op 2147483648"
    body 'line 10: expected a decimal number without leading zeros' 'ptr u64' 'const 0 0' "$op -1"
    body 'line 10: missing field' 'ptr u64' 'const 0 0' "$op"
done
body '' 'ptr u64' 'const 0 0' 'const 1 0' 'store 0 2147483647 1' 'ret -'
body 'line 11: number out of range' 'ptr u64' 'const 0 0' 'const 1 0' 'store 0 2147483648 1'
for op in 'index 0 0 1' 'zero 0' 'copy 0 0'; do
    body '' 'ptr u64' 'const 0 0' 'const 1 0' "$op 1" "$op 2147483647" 'ret -'
    body 'line 11: number out of range' 'ptr u64' 'const 0 0' 'const 1 0' "$op 2147483648"
    body 'line 11: expected a positive number' 'ptr u64' 'const 0 0' 'const 1 0' "$op 0"
    body 'line 11: missing field' 'ptr u64' 'const 0 0' 'const 1 0' "$op"
    body 'line 11: expected the end of the line' 'ptr u64' 'const 0 0' 'const 1 0' "$op 1 1"
done
body 'line 9: number out of range' ptr 'const 0 1'
body 'line 9: expected a decimal number without leading zeros' ptr 'const 0 -1'

# Control flow and results.
body 'line 10: operand of the wrong type' u8 'const 0 0' 'branch 0 1 1' 'block 1' 'trap bounds'
body 'line 9: block 0 is not a jump target' - 'jump 0'
body 'line 10: block 0 is not a jump target' bool 'const 0 0' 'branch 0 0 1' 'block 1' 'ret -'
body 'line 10: block 0 is not a jump target' bool 'const 0 0' 'branch 0 1 0' 'block 1' 'ret -'
body 'line 9: no such block' - 'jump 1'
body 'line 9: number out of range' - 'jump 4294967295'
body 'line 10: no such block' bool 'const 0 0' 'branch 0 2 1' 'block 1' 'ret -'
body 'line 10: no such block' bool 'const 0 0' 'branch 0 1 2' 'block 1' 'ret -'
body 'line 9: missing field' - jump
body 'line 10: missing field' bool 'const 0 0' 'branch 0 1'
body 'line 9: missing field' - ret
body 'line 10: returned value does not match the result' u8 'const 0 0' 'ret 0'

# The result of a function and its callers. Function 0 returns the type of
# its one parameter.
calls() {
    message=$1
    shift
    expect "$message"
    printf 'flow 2\nfunc 0 f 1 u8\nregs u8\nslots -\nblock 0\nret 0\nendfunc\nfunc 1 g 0 void\nregs -\nslots -\nblock 0\nret -\nendfunc\n' >&3
    printf 'func 2 main 0 void\nregs u8 u16\nslots -\nblock 0\nconst 0 0\nconst 1 0\n' >&3
    printf '%s\n' "$@" 'ret -' endfunc 'entry 2' end >&3
}
calls '' 'call 0 0 0' 'call - 1'
calls 'line 20: no such function' 'call - 3'
calls 'line 20: wrong number of arguments' 'call 0 0'
calls 'line 20: wrong number of arguments' 'call 0 0 0 0'
calls 'line 20: wrong number of arguments' 'call - 1 0'
calls 'line 20: argument of the wrong type' 'call 0 0 1'
calls 'line 20: destination does not match the result' 'call 1 0 0'
calls 'line 20: destination does not match the result' 'call - 0 0'
calls 'line 20: destination does not match the result' 'call 0 1'
calls 'line 20: no such register' 'call 0 0 2'
calls 'line 20: missing field' 'call 0'
zeros=$(awk 'BEGIN { for (i = 0; i < 64; i++) printf " 0" }')
calls 'line 20: wrong number of arguments' "call 0 0$zeros"
calls 'line 20: more than 64 arguments' "call 0 0$zeros 0"
calls 'line 20: more than 64 arguments' "rt - println$zeros 0"
text 'line 6: returned value does not match the result' 'flow 2' 'func 0 f 0 u8' 'regs -' 'slots -' 'block 0' 'ret -' endfunc 'entry 0' end
text 'line 7: returned value does not match the result' 'flow 2' 'func 0 f 0 u8' 'regs u16' 'slots -' 'block 0' 'const 0 0' 'ret 0' endfunc 'entry 0' end

# The entry function.
entry='line 2: the entry function takes nothing and returns void or u8'
text "$entry" 'flow 2' 'func 0 f 1 void' 'regs u8' 'slots -' 'block 0' 'ret -' endfunc 'entry 0' end
for type in bool u32 i8 ptr; do
    text "$entry" 'flow 2' "func 0 f 0 $type" 'regs -' 'slots -' 'block 0' 'at 1' 'trap bounds' endfunc 'entry 0' end
done
text 'line 8: no such entry function' 'flow 2' 'func 0 f 0 void' 'regs -' 'slots -' 'block 0' 'ret -' 'endfunc' 'entry 1' end

# Every use needs a value on every path. This covers each operand position,
# one arm of a branch, a loop body that may not run and a later use in the
# same block.
use='register used before it is initialized'
for op in 'move 0 1' 'add 0 1 0' 'add 0 0 1' 'move 1 1'; do
    body "line 10: $use" 'u8 u8' 'const 0 1' "$op" 'ret -'
done
for op in 'offset 0 2 1' 'index 0 2 1 1' 'index 0 0 3 1' 'load 1 2 0' 'store 2 0 1' 'store 0 0 3' 'zero 2 1' 'copy 2 0 1' 'copy 0 2 1' \
    'bounds 1 3' 'bounds 3 1' 'rt - print_bytes 0 3' 'rt - print_bytes 2 1'; do
    body "line 11: $use" 'ptr u64 ptr u64' 'const 0 0' 'const 1 0' "$op" 'ret -'
done
body "line 9: $use" bool 'check 0 bounds' 'ret -'
body "line 9: $use" bool 'branch 0 1 1' 'block 1' 'ret -'
body "line 9: $use" u64 'rt - print_uint 0' 'ret -'
text "line 6: $use" 'flow 2' 'func 0 f 0 u8' 'regs u8' 'slots -' 'block 0' 'ret 0' endfunc 'entry 0' end
# A later register is reported at its line, also if the callee is fine.
two='func 0 f 2 void' 
text "line 12: $use" 'flow 2' "$two" 'regs u8 u8' 'slots -' 'block 0' 'ret -' endfunc \
    'func 1 main 0 void' 'regs u8 u8' 'slots -' 'block 0' 'call - 0 0 1' 'ret -' endfunc 'entry 1' end
text "line 13: $use" 'flow 2' "$two" 'regs u8 u8' 'slots -' 'block 0' 'ret -' endfunc \
    'func 1 main 0 void' 'regs u8 u8' 'slots -' 'block 0' 'const 0 1' 'call - 0 0 1' 'ret -' endfunc 'entry 1' end
body "line 17: $use" 'bool u8' 'const 0 1' 'branch 0 1 2' 'block 1' 'const 1 1' 'jump 3' 'block 2' 'jump 3' 'block 3' 'move 1 1' 'ret -'
body "line 17: $use" 'bool u8' 'const 0 1' 'branch 0 2 1' 'block 1' 'jump 3' 'block 2' 'const 1 1' 'jump 3' 'block 3' 'move 1 1' 'ret -'
body "line 17: $use" 'bool u8' 'const 0 1' 'jump 1' 'block 1' 'branch 0 2 3' 'block 2' 'const 1 1' 'jump 1' 'block 3' 'move 1 1' 'ret -'
# Blocks 1 and 2 meet in block 3, and block 4 uses the register. Whichever
# is visited first, block 4 has to hear about the other one.
body "line 12: $use" 'bool u8' 'const 0 1' 'jump 2' 'block 1' 'move 1 1' 'jump 3' 'block 2' 'branch 0 3 4' 'block 3' 'branch 0 1 4' 'block 4' 'ret -'
body "line 19: $use" 'bool u8' 'const 0 1' 'branch 0 1 2' 'block 1' 'jump 3' 'block 2' 'const 1 1' 'jump 3' 'block 3' 'jump 4' 'block 4' 'move 1 1' 'ret -'
body "line 19: $use" 'bool u8' 'const 0 1' 'branch 0 2 1' 'block 1' 'jump 3' 'block 2' 'const 1 1' 'jump 3' 'block 3' 'jump 4' 'block 4' 'move 1 1' 'ret -'
# Each arm leaves out another register. After them both may be missing.
for uses in 'move 1 1,move 2 2' 'move 2 2,move 1 1'; do
    body "line 18: $use" 'bool u8 u8' 'const 0 1' 'branch 0 1 2' 'block 1' 'const 1 1' 'jump 3' 'block 2' 'const 2 1' 'jump 3' 'block 3' "${uses%,*}" "${uses#*,}" 'ret -'
done
# Registers of different groups of 64. The first line counts, not the
# first register. Block 1 needs all of them, and block 2 writes none.
awk -v missing=63 'BEGIN {
    for (missing = 0; missing <= 130; missing += 1) {
        printf "flow 2\nfunc 0 main 0 void\nregs bool"
        for (i = 0; i < 131; i++) printf " u8"
        print "\nslots -\nblock 0\nconst 0 1\nbranch 0 1 2\nblock 1"
        for (i = 0; i < 131; i++) if (i != missing) print "const " i + 1 " 1"
        print "jump 3\nblock 2"
        for (i = 0; i < 131; i++) print "const " i + 1 " 1"
        print "jump 3\nblock 3"
        for (i = 130; i >= 0; i--) print "move " i + 1 " " i + 1
        printf "ret -\nendfunc\nentry 0\nend\n\001"
    } }' > groups
missing=0
while [ "$missing" -le 130 ]; do
    echo "arm64: line $((8 + 130 + 2 + 131 + 2 + 131 - missing)): $use" >&4
    missing=$((missing + 1))
done
printf '\001' >&3
awk 'BEGIN { RS = "\001"; ORS = "" } $0 != "" && $0 != "\n" { if (n++) print "\001"; print }' groups >&3

# Valid: both arms initialize, the loop starts initialized, a block that no
# path reaches uses anything, and names repeat and have capitals.
body '' 'bool u8' 'const 0 1' 'branch 0 1 2' 'block 1' 'const 1 1' 'jump 3' 'block 2' 'const 1 2' 'jump 3' 'block 3' 'move 1 1' 'ret -'
body '' 'bool u8' 'const 0 1' 'const 1 1' 'jump 1' 'block 1' 'move 1 1' 'branch 0 1 2' 'block 2' 'ret -'
body '' 'bool u8' 'ret -' 'block 1' 'move 1 1' 'branch 0 1 2' 'block 2' 'move 1 1' 'jump 1'
text '' 'flow 2' 'func 0 F_0 0 void' 'regs -' 'slots -' 'block 0' 'ret -' endfunc 'func 1 F_0 8 u8' 'regs u8 u8 u8 u8 u8 u8 u8 u8' 'slots -' \
    'block 0' 'ret 7' endfunc 'func 2 _ 0 u8' 'regs u8' 'slots -' 'block 0' 'const 0 0' 'ret 0' endfunc 'entry 2' end

exec 3>&- 4>&-
./checker < programs 2> got || echo "the checker stopped with status $?"
cmp -s expected got || {
    line=$(awk 'NR == FNR { want[NR] = $0; next } want[FNR] != $0 { exit } END { print FNR + (want[FNR] == $0) }' expected got)
    echo "program $line: expected $(sed -n "${line}p" expected), got $(sed -n "${line}p" got)"
    awk -v n="$line" 'BEGIN { RS = "\001" } NR == n + 1 { print substr($0, 1, 2000) }' programs
    exit 1
}

# The backend refuses with status 1 and writes nothing.
refuses() {
    status=0
    "$backend" > object 2> message || status=$?
    [ "$status" -eq 1 ] || { echo "status $status instead of: $1"; exit 1; }
    [ ! -s object ] || { echo "output despite: $1"; exit 1; }
    [ "$(cat message)" = "arm64: $1" ] || { echo "$(cat message) instead of: $1"; exit 1; }
}
head='flow 2\nfunc 0 f 0 void\nregs i64 u8\nslots -\nblock 0\nat 1\n' tail='endfunc\nentry 0\nend\n'
printf 'flow 1\n' | refuses 'line 1: unsupported version of Flow'
printf "${head}const 1 0\nload 0 1 0\n$tail" | refuses 'line 8: operand of the wrong type'
printf "${head}move 0 0\nret -\n$tail" | refuses "line 7: $use"
printf 'flow 2\nentry 0\nend\n' | refuses 'line 2: no such entry function'
# Every start of a valid file is refused, and so is the file without one of
# its lines or with one character changed to one that is not in Flow. A
# print, store or call can be left out, as can what only they use.
"$backend" < "$here/object.flow" > /dev/null
awk 'BEGIN { RS = "\001"; ORS = "" } {
    size = length($0)
    for (i = 0; i < size; i++) print "\001" substr($0, 1, i)
    for (i = 1; i <= size; i++) print "\001" substr($0, 1, i - 1) "~" substr($0, i + 1)
    cuts = 2 * size
    n = split($0, line, "\n") - 1
    for (i = 1; i <= n; i++) if (line[i] !~ /^(str|store|call) /) {
        print "\001"
        for (k = 1; k <= n; k++) if (k != i) print line[k] "\n"
        cuts++
    }
    print cuts > "cuts"
}' "$here/object.flow" > altered
cuts=$(cat cuts)
./checker < altered 2> altered.got || { echo "the checker stopped with status $?"; exit 1; }
[ "$(wc -l < altered.got)" -eq "$cuts" ] || { echo "$(wc -l < altered.got) answers for $cuts altered files"; exit 1; }
! grep -n -m 1 -x ok altered.got || { echo 'an altered file is accepted'; exit 1; }

# An unconditional branch reaches 128 MiB. Each remainder has at least 7
# instructions, and the one label at the end is out of reach.
if [ "${LARGE:-1}" = 1 ]; then
    awk -v head="$head" -v tail="$tail" 'BEGIN {
        printf head "const 0 1\njump 2\nblock 1\nat 2\n"
        for (i = 0; i < 5000000; i++) print "rem 0 0 0"
        printf "ret -\nblock 2\njump 1\n" tail }' > far.flow
    refuses 'line 2: a branch does not reach its target' < far.flow
    # A limit of the initialization check: every block uses and may miss
    # every register.
    awk 'BEGIN { printf "flow 2\nfunc 0 f 0 void\nregs"; for (i = 0; i < 320000; i++) printf " u8"
        print "\nslots -\nblock 0\njump 1\nblock 1"
        for (i = 0; i < 320000; i++) print "move " i " " i
        for (i = 1; i < 430000; i++) { print "jump " i + 1; print "block " i + 1 }
        print "ret -\nendfunc\nentry 0\nend" }' |
        refuses 'line 2: the limit on blocks times registers of one function is exceeded'
    # One symbol more than a relocation can name.
    awk 'BEGIN { print "flow 2"; for (i = 0; i < 16777202; i++) print "global " i " 1"
        print "func 0 f 0 void\nregs -\nslots -\nblock 0\nret -\nendfunc\nentry 0\nend" }' |
        refuses 'line 16777210: the limit of 16777202 functions, data items and globals is exceeded'
    # The input has a limit, which this file exceeds by one byte.
    { head -c 536870912 /dev/zero; printf x; } | refuses 'line 1: the limit of 512 MiB for the input is exceeded'
fi
echo "$(wc -l < expected | tr -d ' ') programs are refused or accepted as expected, and $cuts altered ones are refused"
