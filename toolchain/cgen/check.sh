#!/bin/sh
# Check the C and Metal back ends.
#   check.sh [COMPILER [PART ...]]    (default target/toolchain/makoto-seed)
# The parts are table, names, programs, stored, metal, cases, masks, heap,
# refusals, window, identity, texts, drivers and same. All of them run by
# default. `programs` builds the two emitters and the case assembler. The other
# parts do not depend on each other. Set KEEP to a directory to keep the
# programs between runs, OPTIMIZE for their C compiler flags, and INTERPRETER
# to a built core-run for `same`. SHARE=1/3 compares only the first of three
# shares of the stored programs. TEXT_CC names the C compiler of the emitted
# programs (default cc, on Windows the clang.exe of the recipe).
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
here=toolchain/cgen
compiler=target/toolchain/makoto-seed
if [ "$#" -gt 0 ]; then compiler=$1; shift; fi
[ "$#" -gt 0 ] || set -- table names programs stored metal cases masks heap refusals window identity texts drivers same
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-cgen.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=${KEEP:-$tmp/bin}
mkdir -p "$bin"
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
bin=$(CDPATH='' cd "$bin" && pwd -P)
emit=$bin/core-emit-c
metal=$bin/core-emit-metal
assemble=$bin/core-cases
fail() { echo "check.sh: $*" >&2; exit 1; }

# compile ARGUMENT... : the compiler of the emitted programs. On Windows it is
# not CC, which is toolchain/host/windows/cc there and only for programs of the
# Makoto compiler. The C library of Windows opens the streams in text mode, so
# streams.c changes them before main. LLVM for Windows has no run-time library
# for the sanitizers, so undefined behavior traps and addresses are not checked.
windows= trapped=
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1 ;; esac
text_cc=${TEXT_CC:-cc}
compile() { "$text_cc" "$@"; }
if [ -n "$windows" ]; then
    text_cc=${TEXT_CC:-C:/Program Files/LLVM/bin/clang.exe}
    echo "check.sh: address and thread sanitizers NOT RUN on Windows, undefined behavior traps" >&2
    "$text_cc" -dM -E -x c - < /dev/null > "$tmp/macros" || fail "no C compiler at $text_cc, see TEXT_CC"
    # That library lacks what clang asks for the features of the processor.
    features=
    if grep '^#define __x86_64__ ' "$tmp/macros" > /dev/null; then
        features="-DMK_CRC64_TEST_PORTABLE -DMK_CCITT_TEST_PORTABLE"
        if grep pclmulqdq /proc/cpuinfo > /dev/null 2>&1; then features=-mpclmul; fi
    fi
    compile() {
        left=$# before='' linking=1
        while [ "$left" -gt 0 ]; do
            argument=$1 left=$((left-1)); shift
            case $argument in
                -fsyntax-only|-c) linking= ;;
                -fsanitize=*) set -- "$@" -fsanitize=undefined; argument=-fsanitize-trap=all ;;
                -fno-sanitize-recover=*|-pthread) continue ;;
                /*) argument=$(cygpath -m -- "$argument") ;;
            esac
            if [ "$before" = -o ] && [ -n "$linking" ]; then argument=$argument.exe; fi
            before=$argument
            set -- "$@" "$argument"
        done
        [ -z "$linking" ] || set -- "$@" -fuse-ld=lld crates/makoto-cgen/tests/support/streams.c
        # shellcheck disable=SC2086
        "$text_cc" $features -D_CRT_SECURE_NO_WARNINGS "$@"
    }
    # The shell chooses the status of a program that trapped, and it can be
    # below 128. Where every exit is accepted, this one is not.
    echo 'int main(int n, char **v) { (void)v; return n + 2147483647; }' > "$tmp/trap.c"
    compile -std=c11 -O0 -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all "$tmp/trap.c" -o "$tmp/trap" || fail "no program that traps"
    trapped=0
    "$tmp/trap" > /dev/null 2>&1 || trapped=$?
    [ "$trapped" != 0 ] || fail "undefined behavior does not trap"
fi

need_emitter() { [ -x "$emit" ] || sh $here/build.sh "$compiler" "$emit"; }
need_metal() { [ -x "$metal" ] || sh $here/build.sh "$compiler" "$metal" metal; }
# The assembler of the validator's cases turns the case files into Core.
need_assembler() {
    [ ! -x "$assemble" ] || return 0
    std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
    v=toolchain/validate
    sh toolchain/build-tool.sh "$compiler" $v/cases.mkt "$assemble" --std "$std" -- toolchain/core/wire \
        toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image \
        toolchain/image/core_ids toolchain/image/core_types $v/val_print $v/val_diag $v/val_types \
        $v/val_spec $v/val_flow $v/val_profile $v/val_body $v/val_records $v/val_graph \
        $v/val_items $v/val_asm $v/val_test_types
}

# The C sources that the emitter copies are still the ones it was built from.
part_table() {
    sh $here/table.sh "$compiler" check || fail "cg_files.mkt differs from the C sources, see table.sh"
    echo "table: the copied C sources are current"
}

# No generated name can be one of the fixed names, see names.sh. The trials
# are names of each kind of family, one of them the name that once clashed.
part_names() {
    trial() { # NAME reached|free
        printf 'fn f() { put(b"static int %s;"); } // mk_s7\n' "$1" > "$tmp/trial.mkt"
        found=free
        sh $here/names.sh "$tmp/trial.mkt" > "$tmp/names" || found=reached
        [ "$found" = "$2" ] || fail "names.sh finds $1 $found, expected $2"
    }
    for name in mk_s128 mk_vec_uint8_t mk_resume0 mk_device_42 mk_batch64_42 'mk_new#'; do trial "$name" reached; done
    trial mk_u128 free
    # A known source of each kind, with the whole answer.
    known() { # FILE STATUS, the answer on standard input
        code=0
        LC_ALL=C sh $here/names.sh --list "$tmp/$1" > "$tmp/names" || code=$?
        [ "$code" = "$2" ] || fail "names.sh ends with $code for a known $1"
        sed "s#$tmp/##" "$tmp/names" | LC_ALL=C sort | cmp - "$tmp/answer" || fail "names.sh finds something else in a known $1"
    }
    printf 'mk_resume0: mk_device_42(); mk_batch64_42(); mk_resume_task();\n' > "$tmp/known.c"
    cat > "$tmp/answer" <<'END'
fixed mk_batch64_42
fixed mk_device_42
fixed mk_resume0
fixed mk_resume_task
mk_batch64_42 (known.c) is a mk_batch{N} name
mk_device_42 (known.c) is a mk_device_{N} name
mk_resume0 (known.c) is a mk_resume{N} name
END
    known known.c 1
    cat > "$tmp/known.mkt" <<'END'
fn mk_s1() { put(b"mk_vec_# mk_plain\nmk_y1 \"mk_y2"); put(b"mk_s mk_drop_all"); } // "mk_s2"
END
    # A comment, a name outside a string and a bare prefix are no fixed names.
    cat > "$tmp/answer" <<'END'
4 fixed names, 1 templates, none reachable
fixed mk_drop_all
fixed mk_plain
fixed mk_y1
fixed mk_y2
template mk_vec_
END
    known known.mkt 0
    printf 'fn f() { let n = named(&mut u.t,b"mk_s",id); let m = named(&mut t,b"mk_even",id); }\n' > "$tmp/known.mkt"
    printf '%s\n' 'fixed mk_even' 'mk_even# (known.mkt) is a template of no listed family' 'template mk_even' 'template mk_s' > "$tmp/answer"
    known known.mkt 1
    printf 'fn f() { put(b"mk_odd#"); }\n' > "$tmp/known.mkt"
    printf '%s\n' 'mk_odd# (known.mkt) is a template of no listed family' 'template mk_odd' > "$tmp/answer"
    known known.mkt 1
    printf 'fn f() { put(b"mk_plain); }\n' > "$tmp/known.mkt"
    printf '%s\n' 'fixed mk_plain' 'known.mkt:1: a string has no end' > "$tmp/answer"
    known known.mkt 1
    source=crates/makoto-cgen/src
    set --
    for file in $here/cg_*.mkt toolchain/recipe/rc_*.mkt; do
        case $file in */cg_files.mkt|*_test.mkt) ;; *) set -- "$@" "$file" ;; esac
    done
    sh $here/names.sh --list "$@" $here/fragments.c $source/*.[ch] $source/sha256/*.[chm]* $source/recipe/*/*.[ch] > "$tmp/names" \
        || { grep -v '^fixed \|^template ' "$tmp/names" >&2; fail "a fixed name is also the name of a generated declaration"; }
    # The scan must see the names that matter.
    for name in mk_u128 mk_unit mk_rt_spawn mk_os_open mk_world_random mk_pending_copy mk_vec_grow; do
        grep -qxF "fixed $name" "$tmp/names" || fail "the scan missed $name"
    done
    for name in mk_s mk_e mk_fn mk_a mk_vec_ mk_bulk_copy mk_resume mk_device_ mk_batch; do
        grep -qxF "template $name" "$tmp/names" || fail "the scan missed the template $name"
    done
    grep 'none reachable$' "$tmp/names"
}

part_programs() { need_emitter; need_metal; need_assembler; echo "programs: built"; }

# Stored programs. cases/reference.txt says where the digests come from. The
# expected text is the output of the Rust emitters, never of these.
digests() {
    if command -v sha256sum > /dev/null 2>&1; then sha256sum -c -; else shasum -a 256 -c -; fi
}
part_stored() {
    need_emitter; need_metal
    gzip -dc $here/cases/reference.tar.gz | (cd "$tmp" && tar xf -)
    mkdir "$tmp/made"
    same=0; alike=0; row=0
    share=${SHARE:-1/1}
    [ "${share%%/*}" -ge 1 ] && [ "${share%%/*}" -le "${share##*/}" ] || fail "SHARE is K/N with K from 1 to N"
    while read -r want name kind rest; do
        case $want in ''|'#'*) continue ;; esac
        row=$((row+1))
        [ $((row%${share##*/})) = $((${share%%/*}%${share##*/})) ] || continue
        core=$tmp/reference/$name.core
        if [ "$want" = refused ]; then
            code=0
            "$metal" "$core" "code::${rest%% *}" --device-function > "$tmp/out" 2> "$tmp/err" || code=$?
            [ "$code" = 1 ] && [ ! -s "$tmp/out" ] || fail "$name ${rest%% *} is not refused"
            printf '%s\n' "${rest#* }" | cmp - "$tmp/err" || fail "$name ${rest%% *}: another refusal"
            alike=$((alike+1)); continue
        fi
        set --
        case $kind in
            lib.*|h|lj|lj.rel|k) for word in $rest; do set -- "$@" --module "$word"; done ;;
            suite*) for word in $rest; do set -- "$@" --case "$word"; done ;;
        esac
        case $kind in
            # shellcheck disable=SC2086
            c) set -- $rest ;;
            # shellcheck disable=SC2086
            rel.c) set -- $rest --release --tune arm64 ;;
            rel-portable|rel-metal) set -- --release --tune "${kind#rel-}" ;;
            lib.c) set -- "$@" --library ;;
            lib.rel.c) set -- "$@" --library --release ;;
            h) set -- "$@" --header ;;
            lj) set -- "$@" --library-json ;;
            lj.rel) set -- "$@" --library-json --release ;;
            k) set -- "$@" --kernels --release ;;
            suite) set -- "$@" --platform macos ;;
            suite-world) set -- "$@" --platform macos --world $here/cases/world.json ;;
            msl) # shellcheck disable=SC2086
                set -- $rest; function=$1 policy=$2; shift 2
                set -- "code::$function" --device-function --policy "$policy" ${1:+--unroll} ;;
            *) fail "unknown kind $kind" ;;
        esac
        program=$emit; [ "$kind" != msl ] || program=$metal
        made=$(echo "$name $kind $rest" | tr ' ' ,)
        "$program" "$core" "$@" > "$tmp/made/$made" || fail "$name $kind $rest is refused"
        if [ "$kind" = suite-world ]; then
            # test_world.c gained this function after the reference was made.
            sed '/^int64_t mk_test_os_steady_ns(void) {$/,/^$/d' "$tmp/made/$made" > "$tmp/older"; mv "$tmp/older" "$tmp/made/$made"
        fi
        echo "$want  $made" >> "$tmp/wanted"
        same=$((same+1))
    done < $here/cases/reference.txt
    (cd "$tmp/made" && digests) < "$tmp/wanted" > "$tmp/compared" 2>&1 \
        || { grep -v ': OK$' "$tmp/compared" >&2; fail "outputs differ from the reference"; }
    echo "stored: $same outputs identical, $alike refusals identical"
}

# Whole calls of `makotoc emit-metal`. cases/metal.txt says where the digests
# and the refusals come from.
part_metal() {
    need_metal
    for file in reference metal; do gzip -dc $here/cases/$file.tar.gz | (cd "$tmp" && tar xf -); done
    mv "$tmp"/metal/*.core "$tmp/reference/"
    list=$here/cases/metal.txt
    mkdir "$tmp/told"
    same=0; alike=0; row=0
    while read -r want name words; do
        case $want in ''|'#'*) continue ;; esac
        row=$((row+1))
        flags=${words%% : *}
        code=0
        # The flags have no blanks.
        # shellcheck disable=SC2086
        (cd "$tmp/metal" && "$metal" "$tmp/reference/$name.core" $flags) > "$tmp/told/$row" 2> "$tmp/err" || code=$?
        if [ "$want" = refused ]; then
            [ "$code" = 1 ] && [ ! -s "$tmp/told/$row" ] || fail "$name $flags: status $code"
            printf '%s\n' "${words#* : }" | cmp - "$tmp/err" || fail "$name $flags: another refusal"
            alike=$((alike+1)); continue
        fi
        [ "$code" = 0 ] && [ ! -s "$tmp/err" ] || fail "$name $flags: status $code $(cat "$tmp/err")"
        echo "$want  $row" >> "$tmp/expected"
        same=$((same+1))
    done < "$list"
    (cd "$tmp/told" && digests) < "$tmp/expected" > "$tmp/compared" 2>&1 \
        || { grep -v ': OK$' "$tmp/compared" >&2; fail "outputs differ from the reference, by row of metal.txt"; }
    # Calls that are wrong for any program.
    wrong=0
    for flags in --release "--items-per-thread 3" "--items-per-thread 8" "--items-per-thread" "--items-per-thread 1 --items-per-thread 1" \
        "--device-function --items-per-thread 2" "--record-sink 2x3" "--schedule-arithmetic" "--mixed-rotations" \
        "--profile-generate --schedule-arithmetic --mixed-rotations" "--profile-generate --profile-use feedback/good.json" \
        "--profile-generate --unroll" "--profile-generate --items-per-thread 1" "--profile-use feedback/good.json --unroll" "--profile-use" \
        "--message-format xml" "--message-format json --message-format json" "--policy none" "--profile-generate --policy scalar" extra; do
        code=0
        # shellcheck disable=SC2086
        (cd "$tmp/metal" && "$metal" "$tmp/reference/metal-maps.core" code::scalar_u32 $flags) > "$tmp/out" 2> "$tmp/err" || code=$?
        [ "$code" = 2 ] && [ ! -s "$tmp/out" ] && [ -s "$tmp/err" ] || fail "status $code for $flags"
        wrong=$((wrong+1))
    done
    for shape in 0x2 2x0 2x3x4 -2x1 3x22 18446744073709551615x2 18446744073709551617x1 x 2x x2 2X3 2 ' 2x3' 2x+ 2x3a; do
        code=0
        "$metal" "$tmp/reference/metal-maps.core" code::scalar_u32 --device-function --record-sink "$shape" > "$tmp/out" 2> "$tmp/err" || code=$?
        [ "$code" = 2 ] && [ ! -s "$tmp/out" ] || fail "status $code for the shape $shape"
        wrong=$((wrong+1))
    done
    echo "metal: $same outputs identical, $alike refusals identical, $wrong wrong calls"
}

# Programs with a known result. They run in both modes, optimized and with
# the sanitizers.
cases=toolchain/validate
strict="-std=c11 -fno-strict-aliasing -Wall -Wextra -Werror"
export UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=halt_on_error=1
linked=
# observe FLAGS NAME MODE STATUS STDOUT STDERR: STATUS any accepts every exit
# that is neither a signal nor a trap.
observe() {
    # shellcheck disable=SC2086
    compile $strict $1 "$tmp/$2.$3.c" $linked -o "$tmp/program" || fail "$2 $3: the C compiler refuses the text"
    code=0
    "$tmp/program" > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
    if [ "$4" = any ]; then [ "$code" -lt 128 ] && [ "$code" != "$trapped" ] || fail "$2 $3: status $code"
    else [ "$code" = "$4" ] || fail "$2 $3: status $code, expected $4"; fi
    printf -- "$5" > "$tmp/want"
    cmp "$tmp/want" "$tmp/stdout" || fail "$2 $3: standard output"
    printf -- "$6" > "$tmp/want"
    cmp "$tmp/want" "$tmp/stderr" || fail "$2 $3: standard error"
    ran=$((ran+1))
}
# run FILE NAME CHECKED_STATUS STDOUT STDERR RELEASE_STATUS STDOUT
run() {
    "$assemble" emit "$1" "$2" > "$tmp/$2.core" || fail "$2: cannot assemble the program"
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
count() { grep -c -- "$2" "$tmp/$1.c" || true; }

part_cases() {
    need_emitter; need_assembler
    ran=0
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
    "$assemble" emit "$tmp/fault.txt" sample_fault > "$tmp/sample_fault.core" || fail "sample_fault: cannot assemble the program"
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

    # The shape that behavior.rs and refusals.rs ask of single programs.
    [ "$(count no_fault.checked mk_checked_fault)" = 0 ] || fail "a fault writer without a fault"
    [ "$(count two_faults.checked 'static _Noreturn void mk_checked_fault(')" = 1 ] || fail "the fault writer is not shared"
    [ "$(count two_faults.checked 'mk_checked_fault("')" = 2 ] || fail "two faults need two calls"
    [ "$(count two_faults.release mk_checked_fault)" = 0 ] || fail "a release has a fault writer"
    [ "$(count bounds_7.release '% UINT64_C(')" = 0 ] || fail "a constant subscript is not folded"
    grep -F '.data[1]' "$tmp/bounds_7.release.c" > /dev/null || fail "a constant subscript is not reduced"
    [ "$(count grouped_locals.checked '^ *MK_UNUSED_LOCAL uint8_t ')" = 2 ] || fail "locals are not grouped by sixteen"
    [ "$(count fault_add.release MK_UNUSED_LOCAL)" = 0 ] || fail "a small function groups its locals"
    echo "cases: $ran runs with the expected result"
}

# Programs of Core 0.2, from src/emission_tests/core02.rs.
part_heap() {
    need_emitter; need_assembler
    ran=0
    h=$here/cases/heap.txt
    normal $h wide 0 '18446744073709551615\n9223372036854775807\n-9223372036854775807\ntrue\n0\n-2\n1\ntrue\ntrue\n1\n9223372036854775807\n-2\n-1024\ntrue\n'
    run $h wide_fault 102 '' 'main::main#s1.overflow.1 <generated>\n' any ''
    normal $h shapes 0 '21\n20\n0\n7\n1\ntrue\nfalse\n'
    run $h variant_fault 106 '' 'main::main#s1.variant.1 <generated>\n' 0 '5\n'
    normal $h vectors 0 '30\n2\n3\n99\n6\n20\n2\n1\n'
    normal $h boxes 0 '6\n8\n41\n3\n1\n'
    normal $h loop_exits 0 '16\n2\n3\n'
    normal $h ranges 0 '9\n17\n24\n0\n'
    run $h range_fault 101 '' 'main::main#s1.bounds.1 <generated>\n' 0 '20\n'
    normal $h constant_loans 0 '10\nhi\n10\n'
    [ "$(count constant_loans.release 'static const mk_a4_uint8_t mk_const0 =')" = 1 ] || fail "a lent constant has no storage"
    [ "$(count constant_loans.release mk_const2)" = 0 ] || fail "an empty constant has storage"
    # Nested initializers keep their order and separators at every length.
    for rows in 0 1 3 257; do
        awk -v n=$rows -v name=nested_$rows 'BEGIN {
            for (i = 0; i < n; i++) value = value " (array u8 0u8 255u8 3u8)"
            type = "(Array (Array u8 3) " n ")"
            print "base " name "\n(package constants)\n(const main::DATA " type " (array (Array u8 3)" value "))"
            print "(fn main::borrow ((data & " type ")) () (do (return)))"
            print "(fn main::main () () (do (call _ main::borrow ((&const main::DATA))) (call _ main::borrow ((&const main::DATA))) (return)))"
            print "(entry main::main)\nend"
        }' > "$tmp/nested.txt"
        want=$(awk -v n=$rows 'BEGIN {
            for (i = 0; i < n; i++) value = value (i ? ", " : "") "{ .data = { UINT64_C(0), UINT64_C(255), UINT64_C(3) } }"
            print " mk_const0 = " (n ? "{ .data = { " value " } }" : "{0}") ";"
        }')
        normal "$tmp/nested.txt" nested_$rows 0 ''
        for mode in checked release; do
            [ "$(grep -cF -- "$want" "$tmp/nested_$rows.$mode.c")" = 1 ] || fail "nested_$rows $mode: another initializer"
        done
    done
    normal $h constant_extend 0 '6\n104\n9\n'
    [ "$(count constant_extend.release mk_const1)" = 0 ] || fail "an empty constant has storage"
    # One run with a runtime that checks the protocol, one with the real one.
    linked=$here/cases/stub_runtime.c
    normal $h tasks 0 '42\n10\n8\n8\n1\n3\n3\n7\n7\n9\n1\n'
    grep -A 1 -F 'mk_rt_set_max_handles(UINT32_C(65536));' "$tmp/tasks.release.c" \
        | grep -F 'mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(0), UINT32_C(256));' > /dev/null || fail "the default runtime limits"
    "$emit" "$tmp/tasks.core" --release --workers 4 --stack-kib 512 --handles 1024 > "$tmp/tuned.c" || fail "tasks is refused with limits"
    grep -A 1 -F 'mk_rt_set_max_handles(UINT32_C(1024));' "$tmp/tuned.c" \
        | grep -F 'mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(4), UINT32_C(512));' > /dev/null || fail "the given runtime limits"
    # The part windows_services of recipe/check.sh runs the program with four
    # tasks on the runtime for Windows. Its stored texts are those of this emitter.
    "$assemble" emit $h contention > "$tmp/contention.core" || fail "contention: cannot assemble the program"
    for mode in checked release; do
        option=; [ $mode = checked ] || option=--release
        # shellcheck disable=SC2086
        "$emit" "$tmp/contention.core" $option --workers 4 --stack-kib 1024 --handles 65536 | cmp - toolchain/recipe/cases/contention-$mode.c \
            || fail "recipe/cases/contention-$mode.c is another text"
    done
    if [ -n "$windows" ]; then
        # The runtime in these files is for the other systems.
        linked=
        echo "heap: contention, steady_ns and host_calls NOT RUN here, windows_services of recipe/check.sh runs contention" >&2
    else
        source=crates/makoto-cgen/src
        case $(uname -m) in arm64|aarch64) switch=rt_switch_arm64.S ;; *) switch=rt_switch_x86_64.S ;; esac
        linked="$source/rt_sched.c $source/host_io.c $source/host_net.c $source/$switch"
        [ "$(uname -s)" = Darwin ] || linked="$linked -pthread"
        normal $h contention 0 '4000\n4000\n'
        normal $h steady_ns 0 'true\n'
    fi
    # Language 0.1 has host calls in development builds only.
    "$assemble" emit $h host_calls > "$tmp/host_calls.core" || fail "host_calls: cannot assemble the program"
    "$emit" "$tmp/host_calls.core" > "$tmp/host_calls.checked.c" || fail "host_calls is refused"
    [ -n "$windows" ] || observe -O2 host_calls checked 0 '-2\n0\ntrue\n' ''
    code=0
    "$emit" "$tmp/host_calls.core" --release > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
    [ "$code" = 1 ] && [ ! -s "$tmp/stdout" ] && grep -F 'native host calls require checked execution' "$tmp/stderr" > /dev/null \
        || fail "a release has the host calls of language 0.1"
    linked=
    # The assembler splits a name at its last ::, Core at the end of the module.
    "$assemble" emit $h method_export | sed 's/"module":"lib::Frame","name":"read"/"module":"lib","name":"Frame::read"/' > "$tmp/method.core"
    "$emit" "$tmp/method.core" --header --module lib > "$tmp/method.h" || fail "method_export is refused"
    grep -F 'uint64_t makoto_7exports_3lib_5Frame_read(const makoto_7exports_s0 *v0);' "$tmp/method.h" > /dev/null || fail "the link name of a method"
    echo "heap: $ran runs with the expected result"
}

# The values that tests/boolean_masks.rs computes beside its programs, here in
# the 64-bit arithmetic of the shell.
masks_1() {
    i=0
    while [ $i -lt 256 ]; do
        x=$((((i+128)&255)-128)) y=$((((i*73+128)&255)-128)) z=$((((i+37+128)&255)-128))
        echo $(( ((x&(y|z))>>1) ^ ~(~z&y) )); i=$((i+1))
    done
}
masks_2() {
    # The halves of d and f are the signed values of 0xaaaaaaaaaaaaaaaa,
    # 0xbbbbbbbbbbbbbbbb, 0x3333333333333333 and 0x4444444444444444.
    i=0
    while [ $i -lt 128 ]; do
        if [ $i -lt 64 ]; then high=0 low=$((1<<i)); else high=$((1<<(i-64))) low=0; fi
        a=$(( ((high^-6148914691236517206) & (~high^3689348814741910323)) ^ 9223372036854775807 ))
        b=$(( ((low^-4919131752989213765) & (~low^4919131752989213764)) ^ -1 ))
        printf '%u\n%u\n%u\n%u\n' $a $b $((a^high)) $((b^low)); i=$((i+1))
    done
}
word() { s=$((s^(s<<13))); s=$((s^((s>>7)&144115188075855871))); s=$((s^(s<<17))); }
masks_3() {
    s=1311768467463790320 i=0
    while [ $i -lt 256 ]; do
        word; p1=$s; word; p2=$s; word; p3=$s; word; p4=$s; word; p5=$s; word; p6=$s; word; p7=$s
        for n in 56 48 32 0; do
            a=$(((p1<<n)>>n)) b=$(((p2<<n)>>n)) c=$(((p3<<n)>>n)) d=$(((p4<<n)>>n)) e=$(((p5<<n)>>n)) f=$(((p6<<n)>>n)) g=$(((p7<<n)>>n))
            printf '%d\n' $((a&b&(c^d^e))) $(((a|b)&(c^d)&(e^f))) $(((a&b)|(~a&c))) $(((a&b)|(b&c)|(a&c))) $((~(a|b|c))) \
                $((~(a|b|c|d|e|f))) $((a^b^c^d^e^f)) $((a^g)) $((a^b)) $(((a^~f)&b&(c^d^e)))
        done
        i=$((i+1))
    done
}
part_masks() {
    need_emitter
    ran=0
    gzip -dc $here/cases/reference.tar.gz | (cd "$tmp" && tar xf -)
    for name in boolean_masks-1 boolean_masks-2 o_masks; do
        case $name in *-1) masks_1 ;; *-2) masks_2 ;; *) masks_3 ;; esac > "$tmp/masks.want"
        for options in "" "--release --tune portable" "--release --tune arm64" "--release --tune metal"; do
            # shellcheck disable=SC2086
            "$emit" "$tmp/reference/$name.core" $options > "$tmp/masks.c" || fail "$name $options is refused"
            for flags in -O2 "-O0 -fno-wrapv -fsanitize=undefined,address -fno-sanitize-recover=all -fno-omit-frame-pointer"; do
                # shellcheck disable=SC2086
                compile $strict $flags "$tmp/masks.c" -o "$tmp/program" || fail "$name $options: the C compiler refuses the text"
                "$tmp/program" > "$tmp/stdout" 2> "$tmp/stderr" || fail "$name $options: status $?"
                [ ! -s "$tmp/stderr" ] && cmp "$tmp/masks.want" "$tmp/stdout" || fail "$name $options: other values"
                ran=$((ran+1))
            done
        done
    done
    echo "masks: $ran runs with the expected values"
}
# Programs that may not come out at all, from tests/refusals.rs.
part_refusals() {
    need_emitter; need_assembler
    ran=0
    r=$here/cases/refusals.txt
    refused=0
    refuse() {
        "$assemble" emit $r "$1" > "$tmp/$1.core" || fail "$1: cannot assemble the program"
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
    refuse own_member error
    normal $r saved_subscript 7 ''
    code=0
    "$emit" "$tmp/saved_subscript.core" --unknown > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
    [ "$code" = 2 ] && [ ! -s "$tmp/stdout" ] || fail "an unknown option is accepted"
    # A native library exports no function that a foreign caller cannot call,
    # in any of its forms.
    keep() {
        "$assemble" emit $r "$1" > "$tmp/$1.core" || fail "$1: cannot assemble the program"
        for form in --library "--library --release" --header --library-json "--kernels --release"; do
            code=0
            # shellcheck disable=SC2086
            "$emit" "$tmp/$1.core" $form --module lib > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
            [ "$code" = 1 ] && [ ! -s "$tmp/stdout" ] || fail "$1 $form: status $code, expected a refusal"
            grep -F 'error[C0722]' "$tmp/stderr" | grep -F "$2" > /dev/null || fail "$1 $form: no $2 in $(cat "$tmp/stderr")"
            refused=$((refused+1))
        done
    }
    for name in vector vectors vectors_mut boxes atomics; do keep export_$name 'own heap or runtime storage'; done
    keep export_network 'effect other than'
    keep export_partial partial
    [ "$(count saved_subscript.checked ', stderr);')" = 1 ] || fail "a saved subscript has more than one fault writer"
    [ "$(count saved_subscript.checked 'mk_checked_fault("')" = 1 ] || fail "a saved subscript has more than one fault"
    [ "$(count saved_subscript.release ', stderr);')" = 0 ] && [ "$(count saved_subscript.release 'exit(')" = 0 ] \
        || fail "a release has fault code"
    echo "refusals: $refused refused, $ran runs with the expected result"
}

# Small programs that print what a module of the emitter finds.
#   tool NEW_PROGRAM MAIN MODULE...
tool() {
    [ ! -x "$1" ] || return 0
    to=$1 main=$2; shift 2
    modules=
    for name do modules="$modules $here/cg_$name"; done
    std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" $here/$main.mkt "$to" --std "$std" -- toolchain/core/wire \
        toolchain/core/declarations toolchain/core/execution toolchain/core/specs toolchain/image/image \
        toolchain/image/core_ids toolchain/image/core_types $modules
}

# The mask window, for every table of four inputs and every read-once formula
# of up to six. The numbers are those of the Rust test at
# revision 48cecfbf.
part_window() {
    tool "$bin/cgen-window" window core text types int files memo unit layout own walk big expr mask
    "$bin/cgen-window" > "$tmp/stdout" || fail "window: status $?"
    printf 'replacements 756 756 756\nreductions right\nformulas 81819\n' | cmp - "$tmp/stdout" || fail "window: other numbers"
    echo "window: every table and every formula"
}

# The identity of an executable graph. The first three digests and the kinds are
# those of the Rust tests at revision 48cecfbf. The others only have to be equal
# or different.
part_identity() {
    tool "$bin/cgen-identity" identity core memo text types unit identity walk sha
    gzip -dc $here/cases/reference.tar.gz | (cd "$tmp" && tar xf -)
    seen() { "$bin/cgen-identity" "$1" | grep "^$2 " | cut -d' ' -f2-; }
    r=$tmp/reference
    [ "$(seen $r/mu-sha-ids.core 6)" = "2 860e7c710e43b22b754072a2bcac6ac1c622bec31ab7db6c38cb9a726c652586 3" ] || fail "identity: the compression of bytes"
    [ "$(seen $r/mu-sha-ids.core 7)" = "3 8be9d35bb3a7ff471e17b6accf19f4b5272300326acb9e5b416bc5d3f4464e37 4" ] || fail "identity: the compression of words"
    [ "$(seen $r/mu-sha-ids.core 9)" = "2 f735c84ccf7a6c9d12a5fc56219fee55bea95940555c3d8c25fcecd90073001b 5" ] || fail "identity: the first rounds"
    # Names, contracts, ghost arguments, assertions, places and the order of functions do not count.
    one=$(seen $r/mu-identity.core 6)
    [ "${one%% *}" = 2 ] || fail "identity: $one"
    [ "$one" = "$(seen $r/mu-identity-other.core 7)" ] || fail "identity: a name or a contract changes it"
    sed 's/"public":false/"public":true/g' $r/mu-identity.core > "$tmp/public.core"
    ! cmp -s "$tmp/public.core" $r/mu-identity.core || fail "identity: nothing to make public"
    [ "$one" = "$(seen "$tmp/public.core" 6)" ] || fail "identity: an export changes it"
    changed=$(seen $r/mu-identity-changed.core 7)
    [ "${changed%% *}" = 2 ] && [ "$one" != "$changed" ] || fail "identity: an operation does not change it"
    # Four functions are the most. A switch, a slice of words and an intrinsic are outside.
    [ "$(seen $r/mu-identity-limits.core 8 | cut -d' ' -f1)" = 4 ] || fail "identity: a graph of four functions"
    for i in 9 10 11 4; do [ "$(seen $r/mu-identity-limits.core $i)" = none ] || fail "identity: function $i has one"; done
    echo "identity: 3 digests, 3 equal graphs, 1 other, 4 without one"
}

sanitized="-O0 -fno-wrapv -fsanitize=undefined,address -fno-sanitize-recover=all -fno-omit-frame-pointer"
# shellcheck disable=SC2086
drive() { # LABEL FLAGS FILE...
    label=$1 flags=$2; shift 2
    compile $strict $flags -Wno-unused-function -I $here/cases/drivers "$@" -o "$tmp/program" || fail "$label: the C compiler refuses the text"
}

# What the generated text must have, where no output of the reference can say so:
# the wanted suites, the modules of a library, the runtime interface, and programs
# that the reference emits only with a complete proof.
text() { # FILE PROGRAM [OPTION...]
    to=$1 from=$tmp/reference/$2.core; label="$2"; shift 2
    code=0
    "$emit" "$from" "$@" > "$tmp/$to" 2> "$tmp/stderr" || code=$?
    label="$label $*"
}
made() { [ "$code" = 0 ] && [ ! -s "$tmp/stderr" ] || fail "$label: status $code, $(cat "$tmp/stderr")"; held=$((held+1)); }
refused() { # WORDS...
    [ "$code" = 1 ] && [ ! -s "$tmp/$to" ] || fail "$label: status $code, expected a refusal"
    for words do grep -F -- "$words" "$tmp/stderr" > /dev/null || fail "$label: no $words in $(cat "$tmp/stderr")"; done
    held=$((held+1))
}
holds() { for words do grep -F -- "$words" "$tmp/$to" > /dev/null || fail "$label: no $words"; held=$((held+1)); done; }
lacks() { for words do ! grep -F -- "$words" "$tmp/$to" > /dev/null || fail "$label: has $words"; held=$((held+1)); done; }
counted() { # NUMBER WORDS: how many lines have them
    [ "$(grep -cF -- "$2" "$tmp/$to")" = "$1" ] || fail "$label: not $1 lines with $2"; held=$((held+1))
}
ordered() { # WORDS...: the first line with each of them, one after the other
    last=0
    for words do
        line=$(grep -nF -- "$words" "$tmp/$to" | head -n 1 | cut -d: -f1)
        [ -n "$line" ] && [ "$line" -ge "$last" ] || fail "$label: $words is missing or too early"
        last=$line; held=$((held+1))
    done
}
part_texts() {
    need_emitter; need_assembler
    held=0
    gzip -dc $here/cases/reference.tar.gz | (cd "$tmp" && tar xf -)
    d=$here/cases/drivers
    # A suite runs the harness that its only argument selects, in the given order.
    text c lowering-1 --case 7 --case 6 --platform macos; made
    sed -n '/^int main(int argc, char \*\*argv) {/,$p' "$tmp/c" > "$tmp/selection"; to=selection
    holds 'if (argc != 2 || !argv[1][0]) return 2;' "if (*p < '0' || *p > '9') return 2;" 'if (selected > (SIZE_MAX - digit) / 10) return 2;' \
        'case 0: (void)mk_fn7(); return 0;' 'case 1: (void)mk_fn6(); return 0;' 'default: return 2;'
    for case in 5 4 99; do
        text c lowering-1 --case 6 --case $case --platform macos; refused 'error[C0101]' 'unit test harnesses'
    done
    # The environment of a suite. Only the programs of a world, and those of Windows,
    # have the readers of test_world.c. Linux and Windows import no unsetenv.
    for platform in macos linux windows; do
        text c core02-1 --case 6 --platform $platform; made
        if [ $platform = macos ]; then holds 'unsetenv('; else lacks 'unsetenv('; fi
        for call in os_arg os_env_get vec_env_copy; do
            if [ $platform = windows ]; then counted 2 "mk_test_$call("; else lacks "mk_test_$call("; fi
        done
    done
    text c core02-1 --case 6 --platform macos --world $here/cases/waits.json; made
    lacks 'unsetenv('
    for call in os_arg os_env_get vec_env_copy; do counted 2 "mk_test_$call("; done
    text c core02-1; made
    lacks mk_test_os_arg mk_test_os_env_get mk_test_vec_env_copy
    # A program that starts itself is alone with its standard input and locks it
    # once. Others may read the stream of a suite or a library, so each byte is
    # read with the lock. From tests/binary_input.rs in crates/kamotsu.
    for mode in "" --release; do
        # shellcheck disable=SC2086
        text c o_stdin $mode; made; holds 'getc_unlocked(stdin)'
        # shellcheck disable=SC2086
        text c o_stdin --library $mode --module main; made; lacks getc_unlocked; holds 'fgetc(stdin)'
    done
    for platform in macos linux windows; do
        text c o_stdin --case 5 --platform $platform; made; lacks getc_unlocked; holds 'fgetc(stdin)'
    done
    # The [runtime] table changes a suite only when it runs under the runtime.
    text plain core02-5 --case 5 --platform macos; made
    text c core02-5 --case 5 --platform macos --workers 3 --stack-kib 512 --handles 1024; made
    cmp "$tmp/plain" "$tmp/c" || fail "the runtime table changes a suite without the runtime"
    text c mu-workers --case 5 --platform macos --workers 3 --stack-kib 512 --handles 1024; made
    holds 'case 0: (void)mk_fn5(); break;' 'if (selected >= 1) return 2;'
    ordered 'mk_rt_set_max_handles(UINT32_C(1024));' 'mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(3), UINT32_C(512));'
    # Every wait of a world, with a runtime that records what it is asked for.
    platform=macos; [ -z "$windows" ] || platform=windows
    text c suite-b --case 12 --platform $platform --world $here/cases/waits.json; made
    sed 's/^int main(/int unit_entry(/' "$tmp/c" > "$tmp/waits.c"; cat $d/waits.c >> "$tmp/waits.c"
    drive "the waits of a world" "-O2 -fwrapv" "$tmp/waits.c"
    code=0; "$tmp/program" || code=$?
    [ "$code" = 0 ] || fail "the waits of a world: status $code"
    held=$((held+1))
    # Host calls of language 0.1: handles are signed and each buffer comes with its extent.
    text c mu-lowering-6; made
    holds 'extern int64_t mk_os_read(int64_t, uint8_t *, uint64_t, uint64_t, uint64_t);' 'mk_os_init(argc, argv);'
    counted 3 '(uint64_t)mk_os_read('
    ordered 'mk_os_read(mk_i_signed(v0, 64), ((*v1)).data, ((*v1)).len' \
        'mk_os_read(mk_i_signed(UINT64_C(18446744073709551615), 64), (v0).data, UINT64_C(4)' '(uint8_t *)0, UINT64_C(0)'
    text c mu-lowering-6 --release; refused 'error[C0102]' 'native host calls require checked execution'
    text c mu-lowering-6 --library --module main; refused 'error[C0102]' 'process-initialized host runtime'
    # The scratch memory of a call exists from before it until after it.
    text c mu-lowering-7; made
    ordered 'scratch0 = calloc(UINT64_C(4), 1)' 'scratch1 = calloc(UINT64_C(8), 1)' 'mk_fn5(&(' 'free(scratch0);' 'free(scratch1);'
    holds '.data = &(uint8_t){0}, .len = UINT64_C(0)' '.data = scratch0, .len = UINT64_C(4)' '.data = scratch1, .len = UINT64_C(8)' ' = mk_fn5(&('
    lacks mk_os_init
    # A library exports only its modules. The other public functions stay used.
    text c mu-exports --library --module hidden; made
    lacks 4code_replace; holds '(void)&mk_fn7;'
    text c mu-exports --header --module hidden; made
    lacks 4code_replace
    # Methods have C names of their own. The reference revision has an older rule.
    for mode in --library "--library --release" --header; do
        # shellcheck disable=SC2086
        text c mu-methods $mode --module code; made
        for name in 4code4Side_code code Side_code; do counted 1 " makoto_x10_6367656e2d7465737473_4code_$name("; done
        lacks ::
        [ "$mode" != --header ] || continue
        echo 'int main(void) { mk_e0 right = { .tag = 1 }; return makoto_x10_6367656e2d7465737473_4code_4code4Side_code(&right) != 9; }' > "$tmp/methods.c"
        cat "$tmp/c" "$tmp/methods.c" > "$tmp/whole.c"
        # shellcheck disable=SC2086
        compile $strict $sanitized "$tmp/whole.c" -o "$tmp/program" && "$tmp/program" || fail "$label: a method cannot be called"
        held=$((held+1))
    done
    # A function that clears its registers keeps its C export, a method too.
    # The stored programs have no public function, so each one becomes public.
    for change in '' 's/"clear_registers":true,//'; do
        for name in 29:4main_ 30:4main3Key_; do
            sed -e 's/"public":false/"public":true/g' -e "$change" "$tmp/reference/cleared_inline-${name%%:*}.core" > "$tmp/reference/changed.core"
            text c changed --header --module main; made
            for function in secret caller other; do counted 1 "_${name#*:}$function("; done
        done
    done
    # A library has one header for both modes.
    text c changed --header --release --module main
    [ "$code" = 2 ] && [ ! -s "$tmp/c" ] || fail "a header takes a mode"; held=$((held+1))
    sed 's/"public":false/"public":true/g' "$tmp/reference/rust_inline-1.core" > "$tmp/reference/open.core"
    text c open --header --module main; made
    for function in leaf guarded caller words; do counted 1 "makoto_x10_6367656e2d7465737473_4main_$function("; done
    # In the forms of cleared_inline.rs each function but main clears its registers
    # in turn. The attribute stands on its two lines and the header stays.
    # marks FILE [ID]: with an ID the program whose function ID clears its registers,
    # without one the functions that return a number, as ID.TYPE
    marks() {
        awk -v want="${2-}" '{
            s = $0; id = 0
            while ((k = index(s,",\"test\":")) > 0) {
                piece = substr(s,1,k+7); s = substr(s,k+8)
                if (want == "") {
                    if (piece !~ /"body":null|"name":"main"[}]/ && match(piece,/"ret":[{]"Int":"[A-Za-z0-9]*"/)) {
                        t = substr(piece,RSTART+14,RLENGTH-15)
                        print id "." (t == "U8" ? "uint8_t" : t == "U32" ? "uint32_t" : t == "U64" || t == "Usize" ? "uint64_t" : t)
                    }
                } else {
                    if (id == want) {
                        p = 0
                        while ((q = index(substr(piece,p+1),"\"decreases\":")) > 0) p += q
                        piece = substr(piece,1,p-1) "\"clear_registers\":true," substr(piece,p)
                    }
                    printf "%s", piece
                }
                id++
            }
            if (want != "") print s
        }' "$1"
    }
    clear='static __attribute__((noinline, disable_tail_calls, zero_call_used_regs("all"))) '
    marked=0
    for name in $(cd "$tmp/reference" && ls cleared_inline-?.core cleared_inline-1?.core cleared_inline-2[0-7].core mu-clear-scan.core); do
        sed 's/"public":false/"public":true/g' "$tmp/reference/$name" > "$tmp/reference/open.core"
        text open.h open --header --module main; made
        for one in $(marks "$tmp/reference/open.core"); do
            marks "$tmp/reference/open.core" "${one%%.*}" > "$tmp/reference/marked.core"
            text c marked --library --release --module main; made
            counted 2 "$clear${one#*.} mk_fn${one%%.*}("
            text h marked --header --module main; made
            cmp "$tmp/open.h" "$tmp/h" || fail "$name: another header"
            marked=$((marked+1))
        done
    done
    [ $marked = 38 ] || fail "$marked functions in the forms of cleared_inline.rs"
    # A literal outside its type is refused wherever it comes from.
    while read -r program type value other; do
        literals=$tmp/reference/$program.core
        sed "s/\"ty\":\"$type\",\"value\":\"$value\"/\"ty\":\"$type\",\"value\":\"$other\"/" "$literals" > "$tmp/reference/changed.core"
        ! cmp -s "$literals" "$tmp/reference/changed.core" || fail "no literal $value of $type"
        text c changed; [ "$code" != 0 ] && [ ! -s "$tmp/c" ] || fail "a literal $other of $type is accepted"
        held=$((held+1))
    done <<'LITERALS'
mu-literals I8 -128 -129
mu-literals I8 127 128
mu-literals I8 127 123);exit(1)
mu-literals I16 -32768 -32769
mu-literals I16 32767 32768
mu-literals I16 32767 123);exit(1)
mu-literals I32 -2147483648 -2147483649
mu-literals I32 2147483647 2147483648
mu-literals I32 2147483647 123);exit(1)
mu-literals I64 -9223372036854775808 -9223372036854775809
mu-literals I64 9223372036854775807 9223372036854775808
mu-literals I64 9223372036854775807 123);exit(1)
mu-literals U8 0 -1
mu-literals U8 255 256
mu-literals U8 255 123);exit(1)
mu-literals U16 0 -1
mu-literals U16 65535 65536
mu-literals U16 65535 123);exit(1)
mu-literals U32 0 -1
mu-literals U32 4294967295 4294967296
mu-literals U32 4294967295 123);exit(1)
mu-literals U64 0 -1
mu-literals U64 18446744073709551615 18446744073709551616
mu-literals U64 18446744073709551615 123);exit(1)
mu-literals Usize 0 -1
mu-literals Usize 18446744073709551615 18446744073709551616
mu-literals Usize 18446744073709551615 123);exit(1)
mu-wide-literals U128 0 -1
mu-wide-literals U128 340282366920938463463374607431768211455 340282366920938463463374607431768211456
mu-wide-literals I128 -170141183460469231731687303715884105728 -170141183460469231731687303715884105729
mu-wide-literals I128 -170141183460469231731687303715884105728 340282366920938463463374607431768211455
LITERALS
    # Every declaration of the runtime agrees with the header of its sources.
    "$assemble" emit $here/cases/heap.txt tasks > "$tmp/reference/tasks.core" || fail "tasks: cannot assemble the program"
    text c mu-host-calls; made
    [ "$(grep -c '^extern int64_t mk_os_' "$tmp/c")" = 51 ] || fail "a host operation has no declaration"
    grep '^extern ' "$tmp/c" > "$tmp/externs"
    text c tasks; made
    grep '^extern ' "$tmp/c" >> "$tmp/externs"
    [ "$(grep -c 'mk_rt_\|mk_heap_' "$tmp/externs")" -ge 18 ] || fail "a runtime function has no declaration"
    { printf '#include <stdint.h>\n#include "rt_abi.h"\n'; cat "$tmp/externs"; } > "$tmp/abi.c"
    compile -std=c11 -Wall -Wextra -Werror -fsyntax-only -I crates/makoto-cgen/src "$tmp/abi.c" || fail "a declaration differs from rt_abi.h"
    sed 's/mk_os_sleep_ms(uint32_t)/mk_os_sleep_ms(uint64_t)/' "$tmp/abi.c" > "$tmp/other.c"
    ! compile -std=c11 -Wall -Wextra -Werror -fsyntax-only -I crates/makoto-cgen/src "$tmp/other.c" 2> /dev/null || fail "another declaration is accepted"
    echo "texts: $held statements hold"
}

# Functions of stored programs, called by the C programs in cases/drivers. A row
# of cases/drivers.txt names a program, the kind of its text, the driver, an edit
# of the text, the expected output, and the functions that the driver calls.
options_of() {
    case $1 in
        c) set -- ;;
        rel.c) set -- --release --tune arm64 ;;
        rel-*) set -- --release --tune "${1#rel-}" ;;
        lib.c) set -- --library --module code ;;
        lib.rel.c) set -- --library --release --module code ;;
        *) fail "unknown kind $1" ;;
    esac
    echo "$@"
}
# 5-7,9 becomes mk_fn5,mk_fn6,mk_fn7,mk_fn9.
functions_of() {
    echo "$1" | tr , '\n' | awk -F- '{ for (i = $1; i <= $NF; i++) { printf "%smk_fn%d", comma, i; comma = "," } }'
}
edited() {
    case $1 in
        -) cat ;;
        noskip) sed 's/if (shared/if (0 \&\& shared/' ;;
        noguard) awk 'NR > 1 { if (before ~ /^ *if \(.*\) \{$/ && index($0, "for (;;)")) { sub(/if \(/, "if (0 \\&\\& (", before); sub(/\) \{$/, ")) {", before) } print before } { before = $0 } END { print before }' ;;
        noclz) sed 's/ULLONG_MAX == UINT64_MAX/0/' ;;
        reads) sed -e 's/(\*v1)\.data\[/(*v1).data[mk_reads++, /' -e '/^#include <string.h>$/a\
static uint64_t mk_reads;' ;;
        count) awk '{ print } $0 == "#include <string.h>" && !done { print "#include \"count.h\""; done = 1 }' ;;
        trap) awk '$0 == "#include <string.h>" && !done { print; print "#include \"trap.h\""; done = 1; next }
            /^static _Noreturn void mk_checked_fault\(/ { sub(/static _Noreturn/, "static _Noreturn __attribute__((unused))"); sub(/mk_checked_fault/, "mk_process_fault") } { print }' ;;
        *) fail "unknown edit $1" ;;
    esac
}
part_drivers() {
    need_emitter
    d=$here/cases/drivers
    gzip -dc $here/cases/reference.tar.gz | (cd "$tmp" && tar xf -)
    ran=0
    # The first fault of an index expression, in the order of evaluation. A release
    # reduces the index 15 of 15 elements to 0, where 73 stands.
    faulting() { # PROGRAM MODES STATUS.CLASS,... FUNCTIONS
        for mode in $(echo "$2" | tr , ' '); do
            # shellcheck disable=SC2046
            "$emit" "$tmp/reference/$1.core" $(options_of $mode) | sed 's/^int main(/int unit_entry(/' > "$tmp/driven.c"
            cat "$d/indices.c" >> "$tmp/driven.c"
            drive "$1 $mode" "$sanitized" "-DPROBES=$(functions_of "$4")" "$tmp/driven.c"
            number=0
            for want in $(echo "$3" | tr , ' '); do
                code=0
                "$tmp/program" $number > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
                if [ $mode = c ]; then [ "$code" = "${want%%.*}" ] && grep -F "#s" "$tmp/stderr" | grep -F ".${want#*.}." > /dev/null
                else [ "$code" = 73 ] && [ ! -s "$tmp/stderr" ]; fi || fail "$1 $mode, function $number: status $code, $(cat "$tmp/stderr")"
                number=$((number+1)); ran=$((ran+1))
            done
        done
    }
    # A program that has an entry: its exit status, its output, and what it says.
    own() { # PROGRAM KIND STATUS STDOUT PLACE
        # shellcheck disable=SC2046
        "$emit" "$tmp/reference/$1.core" $(options_of "$2") > "$tmp/unit.c" || fail "$1 $2 is refused"
        for flags in "-O2 -fwrapv" "$sanitized"; do
            drive "$1 $2" "$flags" "$tmp/unit.c"
            code=0
            "$tmp/program" > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
            [ "$code" = "$3" ] || fail "$1 $2: status $code, expected $3: $(head -c 400 "$tmp/stderr")"
            if [ "$4" = - ]; then [ ! -s "$tmp/stdout" ]; else echo "$4  $tmp/stdout" | digests > /dev/null; fi || fail "$1 $2: other output"
            if [ -z "$5" ]; then [ ! -s "$tmp/stderr" ]; else grep -F "$5" "$tmp/stderr" > /dev/null; fi || fail "$1 $2: $(head -c 400 "$tmp/stderr")"
            ran=$((ran+1))
        done
    }
    while read -r name kind driver edit want rest; do
        case $name in ''|'#'*) continue ;; esac
        if [ "$driver" = indices.c ]; then faulting "$name" "$kind" "$want" "${rest#PROBES=}"; continue; fi
        if [ "$driver" = main ]; then own "$name" "$kind" "$edit" "$want" "$rest"; continue; fi
        # shellcheck disable=SC2046
        "$emit" "$tmp/reference/$name.core" $(options_of "$kind") > "$tmp/unit.c" || fail "$name $kind is refused"
        set --
        for word in $rest; do
            case $word in =*) set -- "$@" "-D${word#=}=1" ;; *) set -- "$@" "-D${word%%=*}=$(functions_of "${word#*=}")" ;; esac
        done
        [ "$edit" != trap ] || set -- "$@" -DCHECKED
        changed=$edit
        case $edit in noskip|noguard|noclz) changed=- ;; esac
        for text in "$edit" "$changed"; do
            # The program has its own entry, which stays unused.
            edited "$text" < "$tmp/unit.c" | sed 's/^int main(/int unit_entry(/' > "$tmp/driven.c"
            [ "$text" = - ] || ! cmp -s "$tmp/unit.c" "$tmp/driven.c" || fail "$name $kind: nothing to edit for $text"
            cat "$d/$driver" >> "$tmp/driven.c"
            for flags in "-O2 -fwrapv" "$sanitized"; do
                [ "$text" = "$changed" ] || [ "$flags" != "$sanitized" ] || continue
                drive "$name $kind" "$flags" "$@" "$tmp/driven.c"
                code=0
                "$tmp/program" > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
                [ "$code" = 0 ] && [ ! -s "$tmp/stderr" ] || fail "$name $kind $driver: status $code, $(head -c 400 "$tmp/stderr") $(head -c 200 "$tmp/stdout")"
                case $want in
                    -) [ ! -s "$tmp/stdout" ] || fail "$name $kind $driver: output" ;;
                    same) if [ "$text" != "$changed" ]; then mv "$tmp/stdout" "$tmp/original"; [ -s "$tmp/original" ] || fail "$name $kind: no output"
                        else cmp "$tmp/original" "$tmp/stdout" || fail "$name $kind $driver: the results change"; fi ;;
                    *) echo "$want  $tmp/stdout" | digests > /dev/null || fail "$name $kind $driver: other output" ;;
                esac
                ran=$((ran+1))
            done
            [ "$text" != "$changed" ] || break
        done
    done < $here/cases/drivers.txt
    # A library in its own unit, with its header, and from several threads.
    for mode in "" --release; do
        # shellcheck disable=SC2086
        "$emit" "$tmp/reference/mu-exchange.core" --library $mode --module code > "$tmp/big.c" || fail "mu-exchange is refused"
        "$emit" "$tmp/reference/mu-exchange.core" --header --module code > "$tmp/big.h" || fail "mu-exchange has no header"
        ! grep -F ' mk_' "$tmp/big.h" > /dev/null || fail "the header of a library has a private name"
        for flags in "-O2 -fwrapv" "-g -fsanitize=address,undefined" "-g -fsanitize=thread"; do
            # Windows has no sanitizer for threads.
            case $windows$flags in 1*=thread) continue ;; esac
            drive "mu-exchange $mode" "$flags" -I "$tmp" "$tmp/big.c" $d/library.c -pthread
            "$tmp/program" > "$tmp/stdout" 2> "$tmp/stderr" && [ ! -s "$tmp/stderr" ] || fail "mu-exchange $mode $flags: $(head -c 400 "$tmp/stderr")"
            ran=$((ran+1))
        done
    done
    echo "drivers: $ran runs with the expected result"
}

# The interpreter and the compiled program see the same Core program and do the
# same: the output, the status, and for a fault its name and the output before it.
# From tests/differential/same_core.rs. INTERPRETER is a built core-run.
part_same() {
    need_emitter; need_assembler
    interpret=${INTERPRETER:-$bin/core-run}
    [ -x "$interpret" ] || sh toolchain/interp/build.sh "$compiler" "$interpret"
    ran=0
    linked=
    same() { # FILE PROGRAM
        "$assemble" emit "$1" "$2" > "$tmp/$2.core" || fail "$2: cannot assemble the program"
        code=0
        "$interpret" run "$tmp/$2.core" > "$tmp/said" 2> "$tmp/notes" || code=$?
        fault=$(sed -n 's/^error\[K0501\]: the program faulted: `\(.*\)`$/\1/p' "$tmp/notes")
        if [ -n "$fault" ]; then
            case $code in 10[1-6]) ;; *) fail "$2: the interpreter faults with status $code" ;; esac
            echo "$fault <generated>" > "$tmp/expected-stderr"
        else
            ! grep '^error' "$tmp/notes" || fail "$2: the interpreter does not finish"
            : > "$tmp/expected-stderr"
        fi
        wanted=$code
        for mode in checked release; do
            # What a release does after a fault is not defined by the interpreter.
            [ -z "$fault" ] || [ $mode = checked ] || continue
            option=; [ $mode = checked ] || option=--release
            # shellcheck disable=SC2086
            "$emit" "$tmp/$2.core" $option > "$tmp/$2.$mode.c" || fail "$2 $mode is refused"
            # shellcheck disable=SC2086
            compile $strict -O2 "$tmp/$2.$mode.c" -o "$tmp/program" || fail "$2 $mode: the C compiler refuses the text"
            code=0
            "$tmp/program" > "$tmp/stdout" 2> "$tmp/stderr" || code=$?
            [ "$code" = "$wanted" ] || fail "$2 $mode: status $code, the interpreter has $wanted"
            cmp "$tmp/said" "$tmp/stdout" || fail "$2 $mode: standard output"
            cmp "$tmp/expected-stderr" "$tmp/stderr" || fail "$2 $mode: standard error"
            ran=$((ran+1))
        done
    }
    s=$cases/cases/samples.txt
    for name in search transfer faults factorial aggregates; do same $s $name; done
    same $here/cases/integers.txt integers
    for name in $(sed -n 's/^base //p' $here/cases/behavior.txt); do same $here/cases/behavior.txt $name; done
    # The program of language 0.2, without those that need the runtime.
    for name in wide wide_fault shapes variant_fault vectors boxes loop_exits ranges range_fault constant_loans constant_extend; do
        same $here/cases/heap.txt $name
    done
    # One call that faults, between two line ends.
    while read -r call; do
        name=$(echo "$call" | tr -c 'a-z0-9\n' _)
        { echo "base $name"; sed -n '/^base faults$/,/^end$/p' $s | sed -e 1d -e '/^(fn main::main/,$d'
          echo "(fn main::main () () (uses Io) (temp r $(echo "$call" | sed 's/.*_//;s/ .*//;s/)//'))"
          echo "(do (call _ println ()) (call r main::$call) (call _ println ()) (return)))"
          echo '(entry main::main)'; echo end; } > "$tmp/one.txt"
        case $call in never*) sed 's/ (temp r never)//; s/(call r main::never/(call _ main::never/' "$tmp/one.txt" > "$tmp/two.txt" && mv "$tmp/two.txt" "$tmp/one.txt" ;; esac
        same "$tmp/one.txt" $name
        [ -n "$fault" ] && [ "$(wc -c < "$tmp/said")" -eq 1 ] || fail "$name: no fault after one line end"
    done <<'CALLS'
add_i32 (2147483647i32 1i32)
div_i32 (-2147483648i32 -1i32)
shl_u32 (4294967295u32 32u32)
shl_u32 (4294967295u32 1u32)
never ()
CALLS
    echo "same: $ran runs as the interpreter says"
}

for part do
    case $part in
        table|names|programs|stored|metal|cases|masks|heap|refusals|window|identity|texts|drivers|same) "part_$part" ;;
        *) echo "check.sh: unknown part $part" >&2; exit 2 ;;
    esac
done
