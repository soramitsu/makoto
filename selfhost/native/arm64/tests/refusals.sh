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
cp "$here/refusals.mkt" "$modules/flow.mkt" "$modules/check.mkt" source
SOURCE=$work/source MAIN=refusals MODULES='flow check' sh "$here/../build.sh" tool "$seed" checker

# Collect programs in one file, each after a byte 1, and what to expect.
exec 3> programs 4> expected
expect() {
    if [ -n "$1" ]; then printf 'arm64: %s\n' "$1" >&4; else echo ok >&4; fi
    printf '\001' >&3
}

# A program on standard input. The message is empty for a valid one.
check() { expect "$1"; cat >&3; }

# A program with one function around the given registers and body lines.
# The body starts at line 5.
body() {
    message=$1 types=$2
    shift 2
    expect "$message"
    printf 'flow 1\nfunc 0 main 0 void\nregs %s\nblock 0\n' "$types" >&3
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

# The framing of the file.
printf '' | check 'line 1: expected flow 1'
text 'line 1: expected flow 1' ''
text 'line 1: expected flow 1' ' flow 1'
text 'line 1: expected flow 1' 'Flow 1'
text 'line 1: missing field' 'flow'
text 'line 1: unsupported version of Flow' 'flow 2'
text 'line 1: unsupported version of Flow' 'flow 01'
text 'line 1: unsupported version of Flow' 'flow  1'
text 'line 1: expected the end of the line' 'flow 1 '
printf 'flow 1\r\nend\r\n' | check 'line 1: unsupported version of Flow'
printf 'flow 1' | check 'line 1: expected the end of the line'
text 'line 2: expected func or entry' 'flow 1' ''
text 'line 2: expected func or entry' 'flow 1' '# comment'
text 'line 2: expected func or entry' 'flow 1' ' data 0 -'
text 'line 2: expected func or entry' 'flow 1' 'end'
text 'no such entry function' 'flow 1' 'entry 0' 'end'
text 'line 3: expected end' 'flow 1' 'entry 0' 'entry 0'
text 'line 4: text after end' 'flow 1' 'entry 0' 'end' ''
text 'line 4: text after end' 'flow 1' 'entry 0' 'end' 'end'
printf 'flow 1\nentry 0\nend' | check 'line 3: expected the end of the line'

# Data items.
text 'line 2: numbers must be dense and in order' 'flow 1' 'data 1 -'
text 'line 3: numbers must be dense and in order' 'flow 1' 'data 0 -' 'data 0 -'
text 'line 2: expected a decimal number without leading zeros' 'flow 1' 'data 00 -'
text 'line 2: expected a decimal number without leading zeros' 'flow 1' 'data x -'
text 'line 2: missing field' 'flow 1' 'data 0'
for hex in '' 6 666 6G A0 0x00 '--'; do
    text 'line 2: expected pairs of hex digits' 'flow 1' "data 0 $hex"
done
text 'line 2: expected the end of the line' 'flow 1' 'data 0 00 00'
text 'line 7: expected func or entry' 'flow 1' 'func 0 f 0 void' 'regs -' 'block 0' 'ret -' 'endfunc' 'data 0 -'

# Function headers.
text 'line 2: numbers must be dense and in order' 'flow 1' 'func 1 f 0 void'
for name in '' 0f f-g f.g 'f$' 'f(' 'é'; do
    text 'line 2: invalid function name' 'flow 1' "func 0 $name 0 void"
done
text 'line 2: missing field' 'flow 1' 'func 0 f'
text 'line 2: missing field' 'flow 1' 'func 0 f 0'
text 'line 2: more than eight parameters' 'flow 1' 'func 0 f 9 void'
text 'line 2: number out of range' 'flow 1' 'func 0 f 4294967296 void'
text 'line 2: number out of range' 'flow 1' 'func 0 f 99999999999999999999999 void'
for type in usize isize u128 U8 int '' u8u8 'u8,'; do
    text 'line 2: unknown type' 'flow 1' "func 0 f 0 $type"
    text 'line 3: unknown type' 'flow 1' 'func 0 f 0 void' "regs u8 $type"
done
text 'line 2: expected the end of the line' 'flow 1' 'func 0 f 0 void u8'
text 'line 3: expected regs' 'flow 1' 'func 0 f 0 void' 'block 0'
text 'line 3: missing field' 'flow 1' 'func 0 f 0 void' 'regs'
text 'line 3: a register cannot be void' 'flow 1' 'func 0 f 0 void' 'regs void'
text 'line 3: expected the end of the line' 'flow 1' 'func 0 f 0 void' 'regs - u8'
text 'line 3: fewer registers than parameters' 'flow 1' 'func 0 f 2 void' 'regs u8'
text 'line 3: fewer registers than parameters' 'flow 1' 'func 0 f 1 void' 'regs -'
awk 'BEGIN { printf "flow 1\nfunc 0 f 0 void\nregs"; for (i = 0; i < 65537; i++) printf " u8"; print "" }' |
    check 'line 3: more than 65536 registers'

# Blocks.
text 'line 4: expected block 0' 'flow 1' 'func 0 f 0 void' 'regs -' 'endfunc'
text 'line 4: expected block 0' 'flow 1' 'func 0 f 0 void' 'regs -' 'ret -'
text 'line 4: numbers must be dense and in order' 'flow 1' 'func 0 f 0 void' 'regs -' 'block 1'
body 'line 6: numbers must be dense and in order' - trap 'block 2' trap
body 'line 6: expected block or endfunc' - trap trap
body 'line 6: expected block or endfunc' - trap ''
body 'line 5: block has no terminator' - 'block 1'
body 'line 6: block has no terminator' - 'rt println' 'block 1' trap
body 'line 6: block has no terminator' - 'rt println'
body 'line 5: unknown instruction' - ''
body 'line 5: unknown instruction' - ' trap'
body 'line 5: unknown instruction' - '# comment'
body 'line 5: expected the end of the line' - 'trap '
body 'line 5: expected the end of the line' - 'ret - 0'
body 'line 5: expected the end of the line' u8 'const 0 1 2'

# Reserved for later versions.
body 'line 5: reserved for a later version of Flow' u64 'slot 0 8'
body 'line 5: reserved for a later version of Flow' u64 'addr 0 0'
body 'line 5: reserved for a later version of Flow' u64 'load 0 0'
body 'line 5: reserved for a later version of Flow' u64 'store 0 0'
body 'line 5: reserved for a later version of Flow' u64 'bounds 0 0'
body 'line 5: reserved for a later version of Flow' u8 'rt read_byte 0'

# Fields of instructions.
for name in shrw divw remw negw Add usub 'add,'; do
    body 'line 5: unknown instruction' u8 "$name 0 0 0"
done
body 'line 5: unknown runtime function' - 'rt fault'
body 'line 5: unknown runtime function' - 'rt print_str'
body 'line 5: unknown runtime function' - 'rt '
body 'line 5: missing field' - 'rt'
body 'line 5: missing field' i64 'rt print_int'
body 'line 5: expected the end of the line' i64 'rt println 0'
body 'line 5: no such data item' - 'str 0'
body 'line 5: missing field' u8 'add 0 0'
body 'line 5: missing field' u8 'not 0'
body 'line 5: expected the end of the line' u8 'not 0 0 0'
body 'line 5: expected the end of the line' u8 'add 0 0 0 0'
body 'line 5: no such register' u8 'move 0 1'
body 'line 5: no such register' u8 'move 1 0'
body 'line 5: no such register' - 'const 0 0'
body 'line 5: expected a decimal number without leading zeros' u8 'move 00 0'
body 'line 5: expected a decimal number without leading zeros' u8 'move 0  0'
body 'line 5: expected a decimal number without leading zeros' u8 'move 0 +0'
body 'line 5: expected a decimal number without leading zeros' u8 'move 0 r0'
body 'line 5: expected a decimal number without leading zeros' u8 'add - 0 0'
printf 'flow 1\nfunc 0 f 0 void\nregs u8\nblock 0\nmove\t0\t0\n' | check 'line 5: unknown instruction'

# Constants are in range and have one spelling.
range() {
    type=$1
    shift
    for value in "$@"; do body 'line 5: number out of range' "$type" "const 0 $value"; done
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
body 'line 5: negative zero' i8 'const 0 -0'
for value in '' - 01 -01 0x1 1e2 +1 --1 true 1.0; do
    body 'line 5: expected a decimal number without leading zeros' i32 "const 0 $value"
done
body 'line 5: expected a decimal number without leading zeros' u32 'const 0 -1'
body 'line 5: expected a decimal number without leading zeros' bool 'const 0 -1'
body '' 'bool u8 u16 u32 u64 i8 i16 i32 i64 i8 i16 i32 i64' 'const 0 1' 'const 1 255' 'const 2 65535' \
    'const 3 4294967295' 'const 4 18446744073709551615' 'const 5 127' 'const 6 32767' 'const 7 2147483647' \
    'const 8 9223372036854775807' 'const 9 -128' 'const 10 -32768' 'const 11 -2147483648' \
    'const 12 -9223372036854775808' 'ret -'

# Every operation refuses a wrong type in every position. There is one
# register of each type, with bool first and the signed types last.
wrong='line 14: operand of the wrong type'
typing() {
    body "$1" 'bool u8 u16 u32 u64 i8 i16 i32 i64' 'const 0 0' 'const 1 0' 'const 2 0' 'const 3 0' 'const 4 0' \
        'const 5 0' 'const 6 0' 'const 7 0' 'const 8 0' "$2" 'ret -'
}
every='0 1 2 3 4 5 6 7 8'
for d in $every; do for a in $every; do
    same=$wrong; [ "$d" -ne "$a" ] || same=
    typing "$same" "move $d $a"
    typing "$same" "not $d $a"
    negation=$same; [ "$d" -ge 5 ] || negation=$wrong
    typing "$negation" "neg $d $a"
    conversion=; [ "$d" -ne 0 ] || conversion=$wrong
    typing "$conversion" "cast $d $a"
    typing "$conversion" "castw $d $a"
done; done
for t in 0 1 8; do for u in 0 1 5 8; do
    integers=$wrong; [ "$t" -ne "$u" ] || [ "$t" -eq 0 ] || integers=
    bits=$wrong; [ "$t" -ne "$u" ] || bits=
    for name in add sub mul addw subw mulw div rem and or xor; do
        expected=$integers
        case $name in and | or | xor) expected=$bits ;; esac
        typing "$expected" "$name $u $t $t"
        typing "$expected" "$name $t $u $t"
        typing "$expected" "$name $t $t $u"
    done
    for name in eq ne lt le gt ge; do
        expected=$integers
        case $name in eq | ne) expected=$bits ;; esac
        typing "$expected" "$name 0 $t $u"
    done
done; done
for name in shl shr shlw; do
    typing '' "$name 5 5 3"
    typing "$wrong" "$name 5 1 3"
    typing "$wrong" "$name 5 5 5"
    typing "$wrong" "$name 5 5 4"
    typing "$wrong" "$name 0 0 3"
done
for name in eq ne lt le gt ge; do typing "$wrong" "$name 1 1 1"; done
typing "$wrong" 'rt print_int 4'
typing "$wrong" 'rt print_int 7'
typing "$wrong" 'rt print_uint 8'
typing "$wrong" 'rt print_bool 1'

# Control flow and results.
body 'line 6: operand of the wrong type' u8 'const 0 0' 'branch 0 1 1' 'block 1' trap
body 'line 5: block 0 is not a jump target' - 'jump 0'
body 'line 6: block 0 is not a jump target' bool 'const 0 0' 'branch 0 0 1' 'block 1' trap
body 'line 6: block 0 is not a jump target' bool 'const 0 0' 'branch 0 1 0' 'block 1' trap
body 'line 5: no such block' - 'jump 1'
body 'line 6: no such block' bool 'const 0 0' 'branch 0 2 1' 'block 1' trap
body 'line 6: no such block' bool 'const 0 0' 'branch 0 1 2' 'block 1' trap
body 'line 5: missing field' - jump
body 'line 6: missing field' bool 'const 0 0' 'branch 0 1'
body 'line 5: missing field' - ret
body 'line 6: returned value does not match the result' u8 'const 0 0' 'ret 0'

# The result of a function and its callers. Function 0 returns the type of
# its one parameter.
calls() {
    message=$1
    shift
    expect "$message"
    printf 'flow 1\nfunc 0 f 1 u8\nregs u8\nblock 0\nret 0\nendfunc\nfunc 1 g 0 void\nregs -\nblock 0\nret -\nendfunc\n' >&3
    printf 'func 2 main 0 void\nregs u8 u16\nblock 0\nconst 0 0\nconst 1 0\n' >&3
    printf '%s\n' "$@" 'ret -' endfunc 'entry 2' end >&3
}
calls '' 'call 0 0 0' 'call - 1'
calls 'line 17: no such function' 'call - 3'
calls 'line 17: wrong number of arguments' 'call 0 0'
calls 'line 17: wrong number of arguments' 'call 0 0 0 0'
calls 'line 17: wrong number of arguments' 'call - 1 0'
calls 'line 17: argument of the wrong type' 'call 0 0 1'
calls 'line 17: destination does not match the result' 'call 1 0 0'
calls 'line 17: destination does not match the result' 'call - 0 0'
calls 'line 17: destination does not match the result' 'call 0 1'
calls 'line 17: no such register' 'call 0 0 2'
calls 'line 17: missing field' 'call 0'
text 'line 5: returned value does not match the result' 'flow 1' 'func 0 f 0 u8' 'regs -' 'block 0' 'ret -' endfunc 'entry 0' end
text 'line 6: returned value does not match the result' 'flow 1' 'func 0 f 0 u8' 'regs u16' 'block 0' 'const 0 0' 'ret 0' endfunc 'entry 0' end

# The entry function.
entry='line 2: the entry function takes nothing and returns void or u8'
text "$entry" 'flow 1' 'func 0 f 1 void' 'regs u8' 'block 0' 'ret -' endfunc 'entry 0' end
text "$entry" 'flow 1' 'func 0 f 0 u32' 'regs -' 'block 0' trap endfunc 'entry 0' end
text "$entry" 'flow 1' 'func 0 f 0 bool' 'regs -' 'block 0' trap endfunc 'entry 0' end
text 'no such entry function' 'flow 1' 'func 0 f 0 void' 'regs -' 'block 0' trap endfunc 'entry 1' end

# Every use needs a value on every path. This covers each operand position,
# one arm of a branch, a loop body that may not run and a later use in the
# same block.
use='register used before it is initialized'
for op in 'move 0 1' 'add 0 1 0' 'add 0 0 1' 'move 1 1'; do
    body "line 6: $use" 'u8 u8' 'const 0 1' "$op" 'ret -'
done
body "line 5: $use" bool 'branch 0 1 1' 'block 1' 'ret -'
body "line 5: $use" u64 'rt print_uint 0' 'ret -'
calls '' 'call 0 0 0'
text "line 5: $use" 'flow 1' 'func 0 f 0 u8' 'regs u8' 'block 0' 'ret 0' endfunc 'entry 0' end
text "line 10: $use" 'flow 1' 'func 0 f 2 void' 'regs u8 u8' 'block 0' 'ret -' endfunc \
    'func 1 main 0 void' 'regs u8 u8' 'block 0' 'call - 0 0 1' 'ret -' endfunc 'entry 1' end
text "line 11: $use" 'flow 1' 'func 0 f 2 void' 'regs u8 u8' 'block 0' 'ret -' endfunc \
    'func 1 main 0 void' 'regs u8 u8' 'block 0' 'const 0 1' 'call - 0 0 1' 'ret -' endfunc 'entry 1' end
body "line 13: $use" 'bool u8' 'const 0 1' 'branch 0 1 2' 'block 1' 'const 1 1' 'jump 3' 'block 2' 'jump 3' 'block 3' 'move 1 1' 'ret -'
body "line 13: $use" 'bool u8' 'const 0 1' 'branch 0 2 1' 'block 1' 'jump 3' 'block 2' 'const 1 1' 'jump 3' 'block 3' 'move 1 1' 'ret -'
body "line 13: $use" 'bool u8' 'const 0 1' 'jump 1' 'block 1' 'branch 0 2 3' 'block 2' 'const 1 1' 'jump 1' 'block 3' 'move 1 1' 'ret -'
# Blocks 1 and 2 meet in block 3, and block 4 uses the register. Whichever
# is visited first, block 4 has to hear about the other one.
body "line 8: $use" 'bool u8' 'const 0 1' 'jump 2' 'block 1' 'move 1 1' 'jump 3' 'block 2' 'branch 0 3 4' 'block 3' 'branch 0 1 4' 'block 4' 'ret -'
body "line 15: $use" 'bool u8' 'const 0 1' 'branch 0 1 2' 'block 1' 'jump 3' 'block 2' 'const 1 1' 'jump 3' 'block 3' 'jump 4' 'block 4' 'move 1 1' 'ret -'
body "line 15: $use" 'bool u8' 'const 0 1' 'branch 0 2 1' 'block 1' 'jump 3' 'block 2' 'const 1 1' 'jump 3' 'block 3' 'jump 4' 'block 4' 'move 1 1' 'ret -'

# Valid: both arms initialize, the loop starts initialized, a block that no
# path reaches uses anything, and names repeat and have capitals.
body '' 'bool u8' 'const 0 1' 'branch 0 1 2' 'block 1' 'const 1 1' 'jump 3' 'block 2' 'const 1 2' 'jump 3' 'block 3' 'move 1 1' 'ret -'
body '' 'bool u8' 'const 0 1' 'const 1 1' 'jump 1' 'block 1' 'move 1 1' 'branch 0 1 2' 'block 2' 'ret -'
body '' 'bool u8' 'ret -' 'block 1' 'move 1 1' 'branch 0 1 2' 'block 2' 'move 1 1' 'jump 1'
text '' 'flow 1' 'func 0 F_0 0 void' 'regs -' 'block 0' trap endfunc 'func 1 F_0 8 u8' 'regs u8 u8 u8 u8 u8 u8 u8 u8' \
    'block 0' 'ret 7' endfunc 'func 2 _ 0 u8' 'regs u8' 'block 0' 'const 0 0' 'ret 0' endfunc 'entry 2' end

# A limit of this implementation.
awk 'BEGIN { printf "flow 1\nfunc 0 f 0 void\nregs"; for (i = 0; i < 65000; i++) printf " u8"
    print ""; for (i = 0; i < 20000; i++) { print "block " i; print "trap" }
    print "endfunc\nentry 0\nend" }' | check 'line 2: function too large to check'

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
head='flow 1\nfunc 0 f 0 void\nregs i64 u8\nblock 0\n' tail='endfunc\nentry 0\nend\n'
printf 'flow 2\n' | refuses 'line 1: unsupported version of Flow'
printf "${head}load 0 1\n$tail" | refuses 'line 5: reserved for a later version of Flow'
printf "${head}const 0 0\nmove 1 0\nret -\n$tail" | refuses 'line 6: operand of the wrong type'
printf "${head}move 0 0\nret -\n$tail" | refuses "line 5: $use"
printf 'flow 1\nentry 0\nend\n' | refuses 'no such entry function'
# An unconditional branch reaches 128 MiB. Each remainder has 13
# instructions.
awk -v head="$head" -v tail="$tail" 'BEGIN {
    printf head "const 0 1\njump 2\nblock 1\n"
    for (i = 0; i < 2600000; i++) print "rem 0 0 0"
    printf "ret -\nblock 2\njump 1\n" tail }' > far.flow
refuses 'a branch does not reach its target' < far.flow
# The input has a limit, which this file exceeds by one byte.
awk 'BEGIN { for (i = 0; i < 65536; i++) line = line "x"; for (i = 0; i < 1024; i++) printf "%s", line; printf "x" }' |
    refuses 'input exceeds 64 MiB'
echo "$(wc -l < expected | tr -d ' ') programs are refused or accepted as expected"
