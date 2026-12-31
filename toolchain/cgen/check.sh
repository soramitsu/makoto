#!/bin/sh
# Check the C back end.
# usage: check.sh [COMPILER] [EMITTER]
# COMPILER defaults to target/toolchain/makoto-seed. EMITTER is a core-emit-c
# that is already built, for repeated runs.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
here=toolchain/cgen
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-cgen.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "check.sh: $*" >&2; exit 1; }

# The C sources that the emitter copies are still the ones it was built from.
sh $here/table.sh "$compiler" check || fail "cg_files.mkt differs from the C sources, see table.sh"
emit=${2:-}
if [ -z "$emit" ]; then emit=$tmp/core-emit-c; sh $here/build.sh "$compiler" "$emit"; fi

# Stored programs. cases/reference.txt says where each one comes from. The
# expected text is the output of the Rust emitter, never of this one.
gzip -dc $here/cases/reference.tar.gz | (cd "$tmp" && tar xf -)
same=0
while read -r name kind modules; do
    case $name in ''|'#'*) continue ;; esac
    set --
    for m in $modules; do set -- "$@" --module "$m"; done
    case $kind in
        c) ;;
        rel.c) set -- "$@" --release --tune arm64 ;;
        lib.c) set -- "$@" --library ;;
        lib.rel.c) set -- "$@" --library --release ;;
        h) set -- "$@" --header ;;
        lj) set -- "$@" --library-json ;;
        k) set -- "$@" --kernels --release ;;
        *) fail "unknown kind $kind" ;;
    esac
    "$emit" "$tmp/reference/$name.core" "$@" > "$tmp/out" || fail "$name.$kind is refused"
    cmp "$tmp/reference/$name.$kind" "$tmp/out" || fail "$name.$kind differs"
    same=$((same+1))
done < $here/cases/reference.txt

# Programs with a known result. They run in both modes, optimized and with
# the sanitizers, as crates/makoto-cgen/tests/behavior.rs runs them.
cases=toolchain/validate
std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
sh toolchain/build-tool.sh "$compiler" $cases/cases.mkt "$tmp/core-cases" --std "$std" -- toolchain/core/wire \
    toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image \
    toolchain/image/core_ids toolchain/image/core_types $cases/val_print $cases/val_diag $cases/val_types \
    $cases/val_spec $cases/val_flow $cases/val_profile $cases/val_body $cases/val_records $cases/val_graph \
    $cases/val_items $cases/val_asm $cases/val_test_types
strict="-std=c11 -fno-strict-aliasing -Wall -Wextra -Werror"
export UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=halt_on_error=1
ran=0
# observe FLAGS NAME MODE STATUS STDOUT STDERR: STATUS any accepts every exit
# that is not a signal.
observe() {
    cc $strict $1 "$tmp/$2.$3.c" -o "$tmp/program" || fail "$2 $3: the C compiler refuses the text"
    code=0
    "$tmp/program" > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
    if [ "$4" = any ]; then [ "$code" -lt 128 ] || fail "$2 $3: status $code"
    else [ "$code" = "$4" ] || fail "$2 $3: status $code, expected $4"; fi
    printf "$5" > "$tmp/want"
    cmp "$tmp/want" "$tmp/stdout" || fail "$2 $3: standard output"
    printf "$6" > "$tmp/want"
    cmp "$tmp/want" "$tmp/stderr" || fail "$2 $3: standard error"
    ran=$((ran+1))
}
# run FILE NAME CHECKED_STATUS STDOUT STDERR RELEASE_STATUS STDOUT
run() {
    "$tmp/core-cases" emit "$1" "$2" > "$tmp/$2.core" || fail "$2: cannot assemble the program"
    "$emit" "$tmp/$2.core" > "$tmp/$2.checked.c" || fail "$2 is refused"
    "$emit" "$tmp/$2.core" --release > "$tmp/$2.release.c" || fail "$2 is refused in release mode"
    for flags in "-O2 -fwrapv" "-O0 -fno-wrapv -fsanitize=undefined,address -fno-sanitize-recover=all -fno-omit-frame-pointer"; do
        observe "$flags" "$2" checked "$3" "$4" "$5"
        observe "$flags" "$2" release "$6" "$7" ''
    done
}
# normal FILE NAME STATUS STDOUT; faults NAME STATUS PLACE CHECKED_STDOUT RELEASE_STATUS RELEASE_STDOUT
normal() { run "$1" "$2" "$3" "$4" '' "$3" "$4"; }
faults() { run $here/cases/behavior.txt "$1" "$2" "$4" "$3.1 <generated>\n" "$5" "$6"; }
b=$here/cases/behavior.txt
normal $b console 0 '-9223372036854775808\n-1\n0\n9223372036854775807\n0\n1\n18446744073709551615\nfalsetrue\0007"\\%%\r\303\251\377\0009'
normal $b console_pairs 0 '18446744073709551615\00018446744073709551615\37718446744073709551615\n-9223372036854775808\n\n7..false\000\377true\na\000\377falsexxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\n'
normal $b nested_aggregates 255 ''
normal $b recursion 120 ''
normal $b patterns 1 ''
faults bounds_0 101 'main::main#s2.bounds' before 0 beforeafter
faults bounds_7 101 'main::main#s2.bounds' before 7 beforeafter
normal $b index_value 1 beforeafter
faults index_value_fault 101 'main::main#s2.bounds' before any beforeafter
normal $b call_results 41 ''
faults call_results_fault 102 'main::bump#s1.overflow' '' 255 ''
normal $b mask_index 73 ''
normal $b rem_index 73 ''
faults rem_index_fault 103 'main::main#s2.div_zero' '' any ''
normal $b alias_index 73 ''
normal $b alias_index_mutable 73 ''
faults alias_index_fault 101 'main::main#s4.bounds' '' any ''
faults grouped_locals 102 'main::main#s18.overflow' '' 7 ''
faults fault_add 102 'main::main#s0.overflow' '' any ''
faults fault_div 103 'main::main#s0.div_zero' '' any ''
faults fault_rem 103 'main::main#s0.div_zero' '' any ''
faults fault_shift 104 'main::main#s0.shift' '' any ''
faults fault_shift_loss 102 'main::main#s0.overflow' '' any ''
faults fault_unreachable 105 'main::main#s0.unreachable' '' any ''
normal $b no_fault 0 ''
faults two_faults 103 'main::main#s0.div_zero' '' any ''
normal $b move_writeback 55 ''
faults empty_slice 101 'main::write#s0.bounds' '' any ''
normal $b ghost_parameter 42 ''
normal $b self_assignment 103 ''
normal $b loop_head_return 87 ''
faults bounds_first 101 'main::main#s1.bounds' '' any true
normal $here/cases/integers.txt integers 173 ''
# The shared samples, with the output that makoto-validate/src/samples.rs gives.
s=$cases/cases/samples.txt
normal $s search 0 '3\nnone\n0\n5\nnone\n'
normal $s transfer 0 'true\n70\n35\nfalse\n70\n35\nfalse\n70\n18446744073709551614\n'
normal $s faults 0 '7\n-3\n255\n-5\n-3\n1\n16\n8\n2147483648\n-4\n200\n20\n9\n'
normal $s factorial 0 '1\n120\n2432902008176640000\n'
normal $s aggregates 200 '1 10\n7 7\n0\n2\n3\n5 0\n-42\ta"b\\\000\377\n'

# A fault in a function that a sample calls keeps the output before it. Only
# the development build defines what this division does.
sed -e 's/^base faults$/base sample_fault/' -e 's/main::div_i32 (-7i32 2i32)/main::div_i32 (-2147483648i32 -1i32)/' $s > "$tmp/fault.txt"
"$tmp/core-cases" emit "$tmp/fault.txt" sample_fault > "$tmp/sample_fault.core" || fail "sample_fault: cannot assemble the program"
"$emit" "$tmp/sample_fault.core" > "$tmp/sample_fault.checked.c" || fail "sample_fault is refused"
observe "-O0 -fno-wrapv -fsanitize=undefined,address -fno-sanitize-recover=all -fno-omit-frame-pointer" \
    sample_fault checked 103 '7\n-3\n255\n-5\n' 'main::div_i32#s0.div_zero.1 <generated>\n'

# 140 structs and as many enums beside a wide integer, as tests/type_names.rs
# has them. The struct with type 128 once had the name of a prelude type.
awk 'BEGIN {
    n = 140
    print "base type_names\n(package type_names)"
    for (k = 0; k < n; k++) printf "(struct main::S%d (a u8))\n(enum main::E%d A B)\n", k, k
    print "(fn main::total () u128 (mut t u128)"
    for (k = 0; k < n; k++) printf "(temp s%d main::S%d) (temp a%d u8) (temp w%d u128) (temp x%d u128) (temp e%d main::E%d) (temp y%d u128)\n", k, k, k, k, k, k, k, k
    print "(do (let t 0u128)"
    for (k = 0; k < n; k++) {
        printf "(let s%d (struct main::S%d %du8)) (let a%d (load (s%d .0))) (let w%d (cast a%d u128)) (let x%d (+ t w%d)) (store t x%d)\n", k, k, k % 7, k, k, k, k, k, k, k
        printf "(let e%d (variant main::E%d 1)) (switch e%d ((v 0)) ((v 1) (let y%d (+ t 1u128)) (store t y%d)))\n", k, k, k, k, k
    }
    print "(return t)))"
    print "(fn main::main () () (uses Io) (temp t0 u128) (temp t1 bool) (temp t2 u64)"
    print "(do (call t0 main::total ()) (let t1 (< t0 100000u128)) (if t1 ((let t2 (cast t0 u64)) (call _ print_uint (t2)) (call _ println ())) ()) (return)))"
    print "(entry main::main)\nend"
}' > "$tmp/types.txt"
normal "$tmp/types.txt" type_names 0 '560\n'
for mode in checked release; do
    grep mk_s128 "$tmp/type_names.$mode.c" > /dev/null || fail "type_names has no struct 128"
    twice=$(sed -n 's/^typedef .*[^A-Za-z0-9_]\([A-Za-z0-9_]*\);$/\1/p' "$tmp/type_names.$mode.c" | sort | uniq -d)
    [ -z "$twice" ] || fail "type_names $mode declares twice: $twice"
done

# Programs that may not come out at all, from tests/refusals.rs.
r=$here/cases/refusals.txt
refused=0
refuse() {
    "$tmp/core-cases" emit $r "$1" > "$tmp/$1.core" || fail "$1: cannot assemble the program"
    for mode in "" --release; do
        code=0
        "$emit" "$tmp/$1.core" $mode > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
        [ "$code" = 1 ] || fail "$1 $mode: status $code, expected a refusal"
        [ ! -s "$tmp/stdout" ] || fail "$1 $mode: C after a refusal"
        grep -F "$2" "$tmp/stderr" > /dev/null || fail "$1 $mode: no $2 in $(cat "$tmp/stderr")"
        refused=$((refused+1))
    done
}
refuse plain_index error
refuse other_root error
refuse no_entry 'not supported in 0.1'
refuse wrong_main error
refuse oversized 'not supported in 0.1'
normal $r saved_subscript 7 ''
code=0
"$emit" "$tmp/no_fault.core" --unknown > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
[ "$code" = 2 ] && [ ! -s "$tmp/stdout" ] || fail "an unknown option is accepted"

# The shape that behavior.rs and refusals.rs ask of single programs.
count() { grep -c -- "$2" "$tmp/$1.c" || true; }
[ "$(count no_fault.checked mk_checked_fault)" = 0 ] || fail "a fault writer without a fault"
[ "$(count two_faults.checked 'static _Noreturn void mk_checked_fault(')" = 1 ] || fail "the fault writer is not shared"
[ "$(count two_faults.checked 'mk_checked_fault("')" = 2 ] || fail "two faults need two calls"
[ "$(count two_faults.release mk_checked_fault)" = 0 ] || fail "a release has a fault writer"
[ "$(count bounds_7.release '% UINT64_C(')" = 0 ] || fail "a constant subscript is not folded"
grep -F '.data[1]' "$tmp/bounds_7.release.c" > /dev/null || fail "a constant subscript is not reduced"
[ "$(count grouped_locals.checked '^ *MK_UNUSED_LOCAL uint8_t ')" = 2 ] || fail "locals are not grouped by sixteen"
[ "$(count fault_add.release MK_UNUSED_LOCAL)" = 0 ] || fail "a small function groups its locals"
[ "$(count saved_subscript.checked ', stderr);')" = 1 ] || fail "a saved subscript has more than one fault writer"
[ "$(count saved_subscript.checked 'mk_checked_fault("')" = 1 ] || fail "a saved subscript has more than one fault"
[ "$(count saved_subscript.release ', stderr);')" = 0 ] && [ "$(count saved_subscript.release 'exit(')" = 0 ] \
    || fail "a release has fault code"

echo "C back end: $same stored outputs identical, $ran runs with the expected result, $refused refusals"
