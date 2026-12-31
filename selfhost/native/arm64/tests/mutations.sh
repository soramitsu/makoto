#!/bin/sh
# Check that the checks notice errors. Each case changes one place in a
# copy of the backend, builds it and runs one of the other scripts, which
# has to fail with the message given here.
#   sh mutations.sh SEED WORK SWEEP PROGRAMS
# SWEEP and PROGRAMS are the working directories of earlier runs of
# sweep.sh and programs.sh. Their references are used again. ONLY is a
# pattern for the names of the cases to run, all by default. JOBS limits
# the parallel cases, 3 by default.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=$1 work=$2 sweep=$3 programs=$4
mkdir -p "$work"
rm -f "$work"/noticed.* "$work"/missed.*
number=0 jobs=${JOBS:-3}
missed() { echo "$1"; echo "$1" >> "$work/missed.$job"; }

# mutant NAME FILE OLD NEW CHECK MESSAGE. OLD occurs once in FILE. CHECK
# is a script, for sweep.sh with a colon and the start of the names, or
# for cases.sh the part of cases.awk or random.
mutant() {
    number=$((number + 1))
    # The jobs share the cases.
    [ $((number % jobs)) -eq "$job" ] || return 0
    case $1 in ${ONLY:-*}) ;; *) return 0 ;; esac
    dir=$work/$1
    rm -rf "$dir"
    mkdir -p "$dir/source" "$dir/check"
    cp "$here"/../*.mkt "$dir/source"
    awk -v old="$3" -v new="$4" '{
            at = index($0, old)
            if (at) { n++; $0 = substr($0, 1, at - 1) new substr($0, at + length(old)) }
            print
        }
        END { exit n != 1 }' "$here/../$2" > "$dir/source/$2" || { missed "$1: the text to change is not in $2 once"; return 0; }
    SOURCE=$dir/source OPTIMIZE=-O0 sh "$here/../build.sh" tool "$seed" "$dir/arm64" || { missed "$1: the changed backend does not build"; return 0; }
    set -- "$1" "$5" "$6"
    status=0
    # A wrong branch can make an endless loop. Stop it after a minute of
    # processor time or a file of 1 GiB.
    (ulimit -t 60 -f 2097152
    case $2 in
        sweep:*) ONLY=${2#sweep:} sh "$here/sweep.sh" "$seed" "$dir/arm64" "$sweep" ;;
        programs)
            cp "$programs"/*.reference "$programs/runtime.o" "$programs/faults.o" "$programs/stack.o" "$programs/interpret" "$dir/check"
            sh "$here/programs.sh" "$seed" "$dir/arm64" "$dir/check" ;;
        random) PARTS='' FIRST=101 LAST=130 sh "$here/cases.sh" "$seed" "$dir/arm64" "$dir/check" ;;
        memory | blocks | calls | faults) PARTS=$2 LAST=0 sh "$here/cases.sh" "$seed" "$dir/arm64" "$dir/check" ;;
        *) LARGE=0 OPTIMIZE=-O0 SOURCE=$dir/source sh "$here/$2.sh" "$seed" "$dir/arm64" "$dir/check" ;;
    esac) > "$dir/log" 2>&1 || status=$?
    [ "$status" -ne 0 ] || { missed "$1: the check $2 did not notice"; return 0; }
    grep -qE "$3" "$dir/log" || { missed "$1: the check $2 failed in another way"; head -5 "$dir/log"; return 0; }
    echo "$1: $(grep -m 1 -E "$3" "$dir/log" | cut -c1-100)"
    echo "$1" >> "$work/noticed.$job"
    # Keep the logs only.
    rm -rf "$dir/check" "$dir/source" "$dir/arm64"
}

all() {
    result='another result or output' fault='another fault'
    # Arithmetic.
    mutant signed-order generate.mkt '{ return encode::LT; }' '{ return encode::LO; }' sweep:lt_ '^lt_i8.*got 0'
    mutant carry generate.mkt 'if subtract { encode::LO } else { encode::HS }' 'if subtract { encode::LO } else { encode::LO }' sweep:add_ '^add_u64.*got'
    mutant minimum generate.mkt 'ADDS_IMMEDIATE, ZERO, m, 1' 'ADDS_IMMEDIATE, ZERO, m, 2' sweep:div_ '^div_i64.*got 0 .*chapter 01 101'
    mutant quotient generate.mkt 'if signed(t) && width(t) < 64 && !checked' 'if false' sweep:div_ '^div_i8.*got 0 .*chapter 01 101'
    mutant divisor generate.mkt 'w.value[second] != usize::MAX;' 'w.value[second] != 0;' sweep:div_i '^div_i(8|16|32|64)_of.*|^div_i(8|16|32|64)_by.*got 0'
    mutant shift-bound generate.mkt 'fault_if(&mut w, encode::HS, 0, flow::SHIFT);' 'fault_if(&mut w, encode::HI, 0, flow::SHIFT);' sweep:shl_ '^shl_u8.*chapter 01 101'
    mutant shift-loss generate.mkt 'put(&mut w, encode::shift_right(17, 16, count, signed(t)));' 'put(&mut w, encode::shift_right(17, 16, count, false));' sweep:shl_ '^shl_i64_by'
    mutant high-product generate.mkt 'encode::SMULH' 'encode::UMULH' sweep:mul_ '^mul_i64.*got'
    mutant cast-sign generate.mkt '(from == U64 && signed(to))' '(from == flow::VOID)' sweep:cast_ '^cast_u64_i64.*got 0 .*chapter 01 101'
    mutant cast-range generate.mkt 'if width(to) < 64 { fits(&mut w, n, to); }' 'if width(to) < 32 { fits(&mut w, n, to); }' sweep:cast_ '^cast_[a-z0-9]*_[iu]32.*got 0 .*chapter 01 101'
    mutant extension generate.mkt 'if width(t) < 64 { put(&mut w, encode::extend(d, d,' 'if width(t) < 32 { put(&mut w, encode::extend(d, d,' sweep:addw_ '^addw_[iu]32'
    mutant narrow-sign encode.mkt 'if signed { size + 4 }' 'if signed { size }' sweep:add_ '^add_i8.*got'
    mutant power generate.mkt 'encode::extend(d, n, power, false)' 'encode::extend(d, n, power + 1, false)' sweep:rem_ '^rem_u8_by'
    mutant swapped-branch generate.mkt 'leap(&mut w, condition ^ 1, x, m)' 'leap(&mut w, condition, x, m)' sweep:eq_ '^eq_.*_taken'
    mutant fused-value generate.mkt 'if user & LAST_A == 0 {' 'if false {' sweep:eq_ '^eq_.*_used|refused|runtime check'
    # Values in machine registers and homes.
    mutant last-use generate.mkt '&b.carried, n, open, y) { code = code | LAST_B; }' '&b.carried, n, false, y) { code = code | LAST_B; }' random "$result|$fault|status|refused"
    mutant last-block generate.mkt '% 256 <= flow::BRANCH;' '% 256 <= flow::JUMP;' random "$result|$fault|status|refused"
    mutant stale-note generate.mkt '            w.epoch += 1;' '' random "$result|$fault|status"
    mutant kept-state generate.mkt 'if n > 0 && !(entered[n] == 1 &&' 'if n > 0 && !(entered[n] >= 1 &&' random "$result|$fault|status"
    mutant eviction generate.mkt 'if w.saved[r] == 0 && !is_noted(&w, r) { save(&mut w, best' 'if false { save(&mut w, best' random "$result|$fault|status"
    mutant call-saves generate.mkt '        if r != NONE && w.saved[r] == 0 && !is_noted(&w, r) { save(&mut w, m' '        if r != NONE && m > 8 && w.saved[r] == 0 && !is_noted(&w, r) { save(&mut w, m' random "$result|$fault|status"
    # A register that is written twice must not count as a constant, and a
    # parameter has been written once.
    mutant always-twice generate.mkt '&& writes[r] == 1 {' '&& writes[r] >= 1 {' random "$result|$fault|status|refused"
    mutant always-parameter generate.mkt '..b.parameters { writes[r] = 1; }' '..b.parameters { writes[r] = 0; }' random "$result|$fault|status|refused"
    # A shared home while the value that was there is still needed.
    mutant shared-carried generate.mkt 'if w.free.len() > 0 && w.carried[r] == 0 {' 'if w.free.len() > 0 {' calls "$result"
    mutant shared-free generate.mkt 'if h == NONE || w.carried[r] == 1 { return; }' 'if h == NONE { return; }' random "$result|$fault|status"
    # Calls.
    mutant stack-parameter generate.mkt '16 + 8 * (r - 8)' '8 * (r - 8)' calls "$result|status"
    mutant stack-argument generate.mkt 'x, SP, 8 * (i - 8));' 'x, SP, 8 * (i - 7));' calls "$result"
    mutant outgoing check.mkt '(b.most_arguments - 7) / 2 * 16' '(b.most_arguments - 8) / 2 * 16' calls "$result|status"
    mutant permutation generate.mkt 'if i < 8 && held < FIRST && held != i &&' 'if i < 8 && held < FIRST && held > i &&' calls "$result"
    mutant returned generate.mkt 'if held != ABSENT && held != 0 {' 'if held != ABSENT && held >= FIRST {' calls "$result|status"
    # Memory.
    mutant store-width generate.mkt 'access(&mut w, encode::STORE, b.types[second], x, base, offset);' 'access(&mut w, encode::STORE, U64, x, base, offset);' memory "$result"
    mutant load-sign generate.mkt 'if op == encode::LOAD && signed(t) && size < 8' 'if op == encode::LOAD && signed(t) && size < 4' memory "$result"
    mutant far-offset generate.mkt '    constant(&mut w, 17, offset);' '    constant(&mut w, 17, offset + 1);' memory "$result|status"
    mutant slot-start generate.mkt 'w.slots + b.slot_starts[number] + k' 'w.slots + b.slot_starts[number]' memory "$result"
    mutant global-size flow.mkt 'p.globals_size += aligned(size);' 'p.globals_size += size / 16 * 16;' memory "$result"
    mutant bss object.mkt 'bss + p.global_starts[k]' 'bss' memory "$result"
    mutant index-scale generate.mkt 'encode::multiply_add(d, m, 17, n)' 'encode::multiply_add(d, n, 17, m)' memory "$result|status"
    mutant zero-rest generate.mkt 'if count % 32 != 0 { clear_step(&mut w, a); }' '' blocks "$result"
    mutant copy-rest generate.mkt 'if count % 32 != 0 { copy_step(&mut w, a, b, 0); }' '' blocks "$result"
    mutant copy-small generate.mkt 'if count % 32 >= 16 {' 'if count % 32 > 16 {' blocks "$result"
    # Faults and the stack.
    mutant bounds generate.mkt 'encode::HS, 0, flow::BOUNDS_FAULT' 'encode::HI, 0, flow::BOUNDS_FAULT' faults "$result"
    mutant class generate.mkt 'constant(&mut w, 0, class);' 'constant(&mut w, 0, class ^ 1);' faults "$fault"
    mutant position generate.mkt '        w.position = value;' '' faults "$fault"
    mutant shared-fault generate.mkt 'for i in 0usize..flow::CLASSES { w.recent[i] = 0; }' '' faults "$fault"
    mutant probe-size generate.mkt 'const PAGE: usize = 16384;' 'const PAGE: usize = 65536;' programs '^guard: '
    mutant probe-order generate.mkt 'hop(&mut w, 3, 0, encode::NE, 0);' 'hop(&mut w, 3, 1, encode::NE, 0);' encodings '^[<>] b.ne 0x1'
    mutant reach encode.mkt 'if forward >= half { return None; }' 'if forward > half { return None; }' encodings 'status|runtime check|^[<>]'
    mutant far-branch generate.mkt 'hop(&mut w, 0, 2, condition ^ 1, x);' 'hop(&mut w, 0, 2, condition, x);' programs '^(long|far): '
    # Encodings and the object.
    mutant shift-right encode.mkt '0x9ac02800' '0x9ac02400' encodings '^[<>] (asr|lsr) x11, x9, x10'
    mutant relocation object.mkt '0x4c000000' '0x5c000000' encodings 'PAGOF12'
    mutant import object.mkt 'if n == 5 { flow::push_bytes(&mut strings, b"_mk_print_bytes\0"); }' 'if n == 5 { flow::push_bytes(&mut strings, b"_mk_eprint_bytes\0"); }' encodings 'print_bytes'
    # The validator.
    mutant initialization check.mkt 'if line != NONE {' 'if false {' refusals 'expected arm64: line 10: register used before it is initialized, got ok'
    mutant join check.mkt 'missing[to] = missing[to] | out;' 'missing[to] = out;' refusals 'expected arm64: line [0-9]*: register used before it is initialized, got (ok|arm64: line)|program'
    mutant groups check.mkt 'let group = number / 64;' 'let group = number / 65;' refusals 'expected arm64|stopped'
    mutant frame-limit check.mkt 'const FRAME: usize = 0x7fffffff;' 'const FRAME: usize = 0x8000000f;' refusals 'one frame is exceeded, got ok'
    mutant call-types check.mkt 'if p.passed[from + k] != p.parameters[first + k] {' 'if false {' refusals 'argument of the wrong type, got ok'
    mutant entry-type check.mkt '(returns != flow::VOID && returns != flow::U8)' '(returns != flow::VOID && returns != flow::U8 && returns != flow::PTR)' refusals 'returns void or u8, got ok'
    mutant constant-range flow.mkt 'usize::MAX >> (64 - width(t))' 'usize::MAX >> (63 - width(t) % 64)' refusals 'expected arm64: line 9: number out of range, got arm64: line 10: block has no'
    mutant count-type flow.mkt 'return to == x && y == U32 && integer(to);' 'return to == x && integer(to);' refusals 'operand of the wrong type, got ok'
    mutant item-end flow.mkt 'if at > size {' 'if at > size + 1 {' refusals 'offset beyond the end of the item, got'
    mutant missing-at flow.mkt 'if faults(code) { position(&s, &b)?; }' '' refusals 'needs an at before it in its block, got ok'
    mutant class-none flow.mkt 'if c == NONE || c == 0 {' 'if c == NONE {' refusals 'unknown fault class, got'
    mutant offset-range flow.mkt 'const MOST: usize = 0x7fffffff;' 'const MOST: usize = 0x80000000;' refusals 'expected arm64: .*(range|exceeded), got'
    mutant trailing flow.mkt 'if s.at != text.len() {' 'if false {' refusals 'text after end, got ok'
    mutant arguments flow.mkt 'if count > PARAMETERS {' 'if count > PARAMETERS + 1 {' refusals 'more than 64 arguments, got'
}
job=0 pids=
while [ "$job" -lt "$jobs" ]; do
    all & pids="$pids $!"
    job=$((job + 1))
done
for pid in $pids; do wait "$pid"; done
if [ -n "$(ls "$work"/missed.* 2> /dev/null)" ]; then echo "missed: $(cat "$work"/missed.* | wc -l | tr -d ' ')"; exit 1; fi
echo "$(cat "$work"/noticed.* | wc -l | tr -d ' ') changes to the backend are noticed"
