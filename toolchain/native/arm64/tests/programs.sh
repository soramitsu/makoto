#!/bin/sh
# Compare Flow programs with the same programs built from the seed's C:
# standard output, standard error and exit status.
#   sh programs.sh SEED BACKEND WORK
# WORK keeps the references and the runtime, so that another backend can be
# checked later without building them again.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 backend=$2 work=$3
cc=${CC:-cc}
mkdir -p "$work"
cd "$work"
[ -f runtime.o ] || sh "$here/../../runtime/build.sh" runtime.o
[ -f faults.o ] || sh "$here/../../runtime/build.sh" faults.o "$here/../../runtime/tests/faults.c"
[ -f stack.o ] || "$cc" -std=c11 -O1 -Wall -Werror -c "$here/guard.c" -o stack.o
count=0

reference() { [ -f "$1.reference" ] || { "$seed" < "$1.mkt" > "$1.c"; "$cc" -std=c11 -O1 -w "$1.c" -o "$1.reference"; }; }

subject() {
    "$backend" < "$1.flow" > "$1.o"
    "$cc" "$1.o" "${2:-runtime}.o" -o "$1.subject" 2> "$1.link" || { cat "$1.link" >&2; exit 1; }
    [ ! -s "$1.link" ] || { echo "$1: the linker complained"; cat "$1.link"; exit 1; }
}

# Run both with the same input, which only the reference reads.
agree() {
    name=$1 input=$2 expected=$3 before=0 after=0
    printf '%s' "$input" | "./${4:-$name}.reference" > "$name.want" 2> "$name.want2" || before=$?
    "./$name.subject" > "$name.got" 2> "$name.got2" < /dev/null || after=$?
    if [ "$before" != "$expected" ]; then echo "$name: the reference has status $before"; exit 1; fi
    if [ "$after" != "$before" ]; then echo "$name: status $after instead of $before"; exit 1; fi
    cmp "$name.want" "$name.got" || { echo "$name: standard output differs"; exit 1; }
    cmp "$name.want2" "$name.got2" || { echo "$name: standard error differs"; exit 1; }
    count=$((count + 1))
}

for name in control calls output; do
    cp "$here/programs/$name.mkt" "$here/programs/$name.flow" .
    reference "$name"
    subject "$name"
done
agree control '' 0
agree calls '' 200
agree output '' 255

# Every runtime function, also at the end of the input. The seed has no
# program like this one, so the reference is the interpreter.
[ -f interpret ] || "$cc" -std=c11 -O1 -Wall -Wextra -Werror "$here/interpret.c" -o interpret
cp "$here/programs/functions.flow" .
subject functions faults
before=0 after=0
printf A | ./interpret functions.flow > functions.want 2> functions.want2 || before=$?
printf A | ./functions.subject > functions.got 2> functions.got2 || after=$?
[ "$before" -eq 101 ] && [ "$after" -eq 101 ] && cmp functions.want functions.got && cmp functions.want2 functions.got2 ||
    { echo "functions: status $after"; exit 1; }
count=$((count + 1))

# The build script links the same program.
RUNTIME=runtime.o sh "$here/../build.sh" program "$backend" calls.flow built
status=0
./built > built.got || status=$?
[ "$status" -eq 200 ] || { echo "built: status $status"; exit 1; }
cmp calls.want built.got

# A failed write is a fault, here at the final flush.
for kind in reference subject; do
    status=0
    "./output.$kind" >&- 2> "closed.$kind" || status=$?
    [ "$status" -eq 101 ] || { echo "$kind: status $status with standard output closed"; exit 1; }
done
cmp closed.reference closed.subject
grep -qx 'Makoto runtime check failed' closed.subject

sizes='1 2 3 510 511 512 513 1022 1024 4095 4096 4097 4098 5000 8192 8195'
awk -v sizes="$sizes" -f "$here/frames.awk" > frames.flow
{
    cat <<'M'
fn fill(size: u64, depth: u64) -> u64 {
    let mut total = 0u64;
    if depth > 0 { total = fill(size, depth - 1); }
    let mut k = 0u64;
    while k < size {
        let mut at = k / 2;
        if k % 2 == 1 { at = size - (k + 1) / 2; }
        total = total *% 31 +% (at * at + 1 + depth);
        k += 1;
    }
    total +% depth
}
M
    echo 'fn main() uses io {'
    for size in $sizes; do echo "    print_uint(fill($size, 2)); println();"; done
    echo '}'
} > frames.mkt
reference frames
subject frames
agree frames '' 0

# A loop whose body has more code than a conditional branch can cross,
# with a branch over it that is taken in one of the iterations. With
# start 1 the checked sum in the first block overflows, and its fault is
# after all of the code.
long() { awk -v n=140000 -v start="$1" 'BEGIN {
    print "flow 2\nfunc 0 main 0 void\nregs u64 u64 u64 bool u64\nslots -\nblock 0\nat 123\nconst 0 0\nconst 1 7"
    print "const 4 " (start ? "18446744073709551615" : "0") "\nconst 2 " start "\nadd 0 4 2\njump 1"
    print "block 1\nconst 2 4\nlt 3 0 2\nbranch 3 2 5"
    print "block 2\nconst 2 2\neq 3 0 2\nbranch 3 4 3"
    print "block 3"
    for (i = 0; i < n; i++) print "mulw 1 1 1\naddw 1 1 0"
    print "jump 4\nblock 4\nat 5\nconst 4 1\nadd 0 0 4\nrt - print_uint 1\nrt - println\njump 1"
    print "block 5\nret -\nendfunc\nentry 0\nend"
}'; }
long 0 > long.flow
cat > long.mkt <<'M'
fn main() uses io {
    let mut i = 0u64;
    let mut x = 7u64;
    while i < 4 {
        if i != 2 {
            let mut k = 0u32;
            while k < 140000 { x = x *% x +% i; k += 1; }
        }
        i += 1;
        print_uint(x);
        println();
    }
}
M
reference long
subject long
size=$(otool -l long.o | awk '/sectname __text/ { here = 1 } here && $1 == "size" { print $2; exit }')
[ "$((size))" -gt 1048576 ] || { echo "long: only $((size)) bytes of code"; exit 1; }
agree long '' 0
long 1 > far.flow
subject far faults
status=0
./far.subject > far.got 2> far.got2 || status=$?
[ "$status" -eq 101 ] && [ "$(cat far.got2)" = 'fault 2 123' ] || { echo "far: status $status, $(cat far.got2)"; exit 1; }

# Recursion without an end stops in the guard page, for frames of every
# kind: without slots, just below a page, one page, and many. Each writes
# only the lowest byte of its slot.
for size in 0 16 16336 16352 16368 16384 32752 32768 40000 65536 1000000; do
    {
        printf 'flow 2\nfunc 0 down 1 u64\nregs u64 u64 ptr\n'
        if [ "$size" -eq 0 ]; then printf 'slots -\nblock 0\n'; else printf 'slots %s\nblock 0\naddr 2 slot 0 0\nstore 2 0 0\n' "$size"; fi
        printf 'const 1 1\naddw 1 0 1\ncall 1 0 1\naddw 0 0 1\nret 0\nendfunc\n'
        printf 'func 1 main 0 void\nregs u64\nslots -\nblock 0\nrt - println\nconst 0 0\ncall 0 0 0\nrt - println\nret -\nendfunc\nentry 1\nend\n'
    } > guard.flow
    subject guard stack
    ./guard.subject > guard.got || { echo "guard: a frame with $size bytes: status $?, $(cat guard.got)"; exit 1; }
    count=$((count + 1))
done
# With the runtime a signal ends the program, and nothing runs after it.
subject guard
status=0
sh -c './guard.subject > guard.got 2> guard.got2' 2> /dev/null || status=$?
[ "$status" -gt 128 ] && [ ! -s guard.got2 ] && [ "$(wc -c < guard.got)" -le 1 ] || { echo "guard: status $status with the runtime"; exit 1; }

# One program for each kind of fault, all against one reference that reads
# which case to run. Each prints an unfinished line before the fault and
# would print more after it. Another runtime prints the class and position.
# Fields: the class, registers, Flow lines separated by a comma, and the
# Makoto statements.
number=0
printf 'fn inner(n: u32) -> u32 uses io { print_str("inner "); if n == 0 { print_uint(7); let z = 1u32 / n; return z; } inner(n - 1) }\n' > faults.mkt
: > faults.arms
: > faults.classes
fault() {
    letter=$(printf '%b' "\\0$(printf '%o' $((97 + number)))")
    number=$((number + 1))
    printf 'fn case_%s() uses io { print_str("before "); %s print_str("after"); println(); }\n' "$letter" "$4" >> faults.mkt
    printf '    if c == %d { case_%s(); }\n' "$((96 + number))" "$letter" >> faults.arms
    echo "$letter $1 $((number * 70000))" >> faults.classes
    {
        printf 'flow 2\ndata 0 6265666f726520\ndata 1 6166746572\ndata 2 696e6e657220\n'
        printf 'func 0 main 0 void\nregs %s\nslots -\nblock 0\nat 1\nstr 0\nat %d\n' "$2" "$((number * 70000))"
        printf '%s\n' "$3" | tr ',' '\n'
        case $3 in *trap*) ;; *) printf 'str 1\nrt - println\nret -\n' ;; esac
        printf 'endfunc\n'
        printf 'func 1 inner 1 u32\nregs u32 u32 bool u64\nslots -\nblock 0\nstr 2\nconst 1 0\neq 2 0 1\nbranch 2 1 2\n'
        printf 'block 1\nat %d\nconst 3 7\nrt - print_uint 3\nconst 1 1\ndiv 1 1 0\nret 1\n' "$((number * 70000))"
        printf 'block 2\nat 3\nconst 1 1\nsub 1 0 1\ncall 1 1 1\nret 1\nendfunc\nentry 0\nend\n'
    } > "fault_$letter.flow"
}
fault 2 'u8 u8' 'const 0 255,const 1 1,add 0 0 1' 'let a = 255u8; let b = 1u8; let c = a + b;'
fault 2 'u64 u64' 'const 0 0,const 1 1,sub 0 0 1' 'let a = 0u64; let b = 1u64; let c = a - b;'
fault 2 'i64 i64' 'const 0 4294967296,const 1 -4294967296,mul 0 0 1' 'let a = 4294967296i64; let b = -4294967296i64; let c = a * b;'
fault 3 'u32 u32' 'const 0 5,const 1 0,div 0 0 1' 'let a = 5u32; let b = 0u32; let c = a / b;'
fault 2 'i64 i64' 'const 0 -9223372036854775808,const 1 -1,div 0 0 1' 'let a = -9223372036854775808i64; let b = -1i64; let c = a / b;'
fault 3 'i16 i16' 'const 0 5,const 1 0,rem 0 0 1' 'let a = 5i16; let b = 0i16; let c = a % b;'
fault 2 'i8 i8' 'const 0 -128,const 1 -1,rem 0 0 1' 'let a = -128i8; let b = -1i8; let c = a % b;'
fault 4 'u32 u32' 'const 0 0,const 1 32,shl 0 0 1' 'let a = 0u32; let b = 32u32; let c = a << b;'
fault 2 'i64 u32' 'const 0 1,const 1 63,shl 0 0 1' 'let a = 1i64; let b = 63u32; let c = a << b;'
fault 4 'u64 u32' 'const 0 1,const 1 64,shlw 0 0 1' 'let a = 1u64; let b = 64u32; let c = a <<% b;'
fault 4 'u16 u32' 'const 0 1,const 1 16,shr 0 0 1' 'let a = 1u16; let b = 16u32; let c = a >> b;'
fault 2 'i32' 'const 0 -2147483648,neg 0 0' 'let a = -2147483648i32; let c = -a;'
fault 2 'u64 i8' 'const 0 18446744073709551615,cast 1 0' 'let a = 18446744073709551615u64; let c = a as i8;'
fault 2 'i16 u32' 'const 0 -1,cast 1 0' 'let a = -1i16; let c = a as u32;'
fault 11 '-' 'trap assertion' 'let f = false; assert f;'
fault 11 'bool' 'const 0 0,check 0 assertion' 'let f = false; assert f;'
fault 1 'u64 u64' 'const 0 4,const 1 4,bounds 0 1' 'let a = [1u8, 2, 3, 4]; let mut i = 0usize; while i < 4 { i += 1; } let c = a[i];'
fault 3 'u32' 'const 0 3,call 0 1 0' 'let c = inner(3);'
{ echo 'fn main() uses io { let mut c = 0u8; match read_byte() { Some(b) => { c = b; }, None => {}, }'; cat faults.arms; echo '}'; } >> faults.mkt
reference faults
k=0
while [ "$k" -lt "$number" ]; do
    letter=$(printf '%b' "\\0$(printf '%o' $((97 + k)))")
    subject "fault_$letter"
    agree "fault_$letter" "$letter" 101 faults
    grep -q '^before' "fault_$letter.got"
    if grep -q after "fault_$letter.got"; then echo "fault_$letter: effect after the fault"; exit 1; fi
    subject "fault_$letter" faults
    "./fault_$letter.subject" > "fault_$letter.got" 2> "fault_$letter.got2" || true
    want=$(awk -v letter="$letter" '$1 == letter { print "fault", $2, $3 }' faults.classes)
    [ "$(cat "fault_$letter.got2")" = "$want" ] || { echo "fault_$letter: $(cat "fault_$letter.got2") instead of $want"; exit 1; }
    k=$((k + 1))
done

# More output than any buffer before a fault.
cat > flood.mkt <<'M'
fn main() uses io {
    let mut n = 20000u32;
    while true { print_uint(n as u64); n -= 1; }
}
M
cat > flood.flow <<'F'
flow 2
func 0 main 0 void
regs u32 u32 u64
slots -
block 0
const 0 20000
const 1 1
jump 1
block 1
at 9
cast 2 0
rt - print_uint 2
sub 0 0 1
jump 1
endfunc
entry 0
end
F
reference flood
subject flood
agree flood '' 101
echo "$count programs agree with the seed"
