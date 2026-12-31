#!/bin/sh
# Check that the checks notice errors. Each case changes one place in a
# copy of the backend, builds it and runs one of the other scripts, which
# has to fail with the message given here.
#   sh mutations.sh SEED WORK SWEEP PROGRAMS
# SWEEP and PROGRAMS are the working directories of earlier runs of
# sweep.sh and programs.sh. Their references are used again.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 work=$2 sweep=$3 programs=$4
mkdir -p "$work"

# mutant NAME FILE OLD NEW CHECK MESSAGE. OLD occurs once in FILE.
mutant() {
    dir=$work/$1
    rm -rf "$dir"
    mkdir -p "$dir/source" "$dir/check"
    cp "$here"/../*.mkt "$dir/source"
    awk -v old="$3" -v new="$4" '{
            at = index($0, old)
            if (at) { n++; $0 = substr($0, 1, at - 1) new substr($0, at + length(old)) }
            print
        }
        END { exit n != 1 }' "$here/../$2" > "$dir/source/$2" || { echo "$1: the text to change is not in $2 once"; return 1; }
    SOURCE=$dir/source sh "$here/../build.sh" tool "$seed" "$dir/arm64" || { echo "$1: the changed backend does not build"; return 1; }
    set -- "$1" "$5" "$6"
    status=0
    case $2 in
        sweep) sh "$here/sweep.sh" "$seed" "$dir/arm64" "$sweep" ;;
        programs)
            cp "$programs"/*.reference "$dir/check"
            sh "$here/programs.sh" "$seed" "$dir/arm64" "$dir/check" ;;
        *) SOURCE=$dir/source sh "$here/$2.sh" "$seed" "$dir/arm64" "$dir/check" ;;
    esac > "$dir/log" 2>&1 || status=$?
    [ "$status" -ne 0 ] || { echo "$1: $2.sh did not notice"; return 1; }
    grep -qE "$3" "$dir/log" || { echo "$1: $2.sh failed in another way"; head -5 "$dir/log"; return 1; }
    echo "$1: $(grep -m 1 -E "$3" "$dir/log" | cut -c1-100)"
}

# Three at a time.
first() {
    mutant signed-order generate.mkt '{ encode::LT }' '{ encode::LO }' sweep '^lt_i8.*got 0'
    mutant carry generate.mkt 'encode::HS } else { encode::LO' 'encode::HS } else { encode::HS' sweep '^add_u64.*got'
    mutant minimum generate.mkt 'ADDS_IMMEDIATE, ZERO, 10, 1' 'ADDS_IMMEDIATE, ZERO, 10, 2' sweep '^div_i64.*got 0 .*chapter 01 101'
    mutant shift-bound generate.mkt 'require(&mut c, encode::LO)' 'require(&mut c, encode::LS)' sweep '^shlw?_u8.*0x8\): got 0 .*chapter 01 101'
    mutant high-product generate.mkt 'encode::SMULH' 'encode::UMULH' sweep '^mul_i64.*got'
    mutant cast-sign generate.mkt '(from == flow::U64 && signed(to))' '(from == flow::VOID)' sweep '^cast_u64_i8.*got 0 .*chapter 01 101'
}
second() {
    mutant narrow-sign encode.mkt 'if signed { size + 4 }' 'if signed { size }' sweep '^cast_u8_i8.*got 0 .*chapter 01 101'
    mutant shift-right encode.mkt '0x9ac02800' '0x9ac02400' encodings '^[<>] (asr|lsr) x11, x9, x10'
    mutant probe generate.mkt 'conditional(12, 0' 'conditional(8, 0' encodings '^[<>] b.ne 0x1[04]'
    mutant relocation object.mkt '0x4c000000' '0x5c000000' encodings 'PAGOF12'
    mutant initialization check.mkt 'if report && !good' 'if false' refusals 'expected arm64: line 6: register used before it is initialized, got ok'
    mutant join check.mkt 'if met != sets[first + i]' 'if false' refusals 'expected arm64: line [0-9]*: register used before it is initialized, got ok'
}
third() {
    mutant polarity generate.mkt 'conditional(0, 8, encode::EQ)' 'conditional(0, 8, encode::NE)' programs '^control: '
    mutant arguments generate.mkt 'p.arguments[op.a + i]' 'p.arguments[op.a + op.b - 1 - i]' programs '^(control|calls): standard output differs'
    mutant reach generate.mkt 'r < REACH' 'r <= REACH' programs 'arm64: a branch does not reach its target'
    mutant far-slot generate.mkt 'constant(&mut c, 17, (r * 8) as u64)' 'constant(&mut c, 17, (r * 8 - 8) as u64)' programs '^frames: '
    mutant constant-range flow.mkt 'u64::MAX >> (65 - width(t))' 'u64::MAX >> (64 - width(t))' refusals 'expected arm64: line 5: number out of range, got arm64: line 6: block has no'
    mutant operand check.mkt 'return to == a && b == flow::U32 && flow::integer(to)' 'return to == a && flow::integer(to)' refusals 'expected arm64: line 14: operand of the wrong type, got ok'
}
first & a=$!
second & b=$!
third & c=$!
status=0
for job in $a $b $c; do wait "$job" || status=1; done
[ "$status" -eq 0 ] || exit 1
echo '18 changes to the backend are noticed'
