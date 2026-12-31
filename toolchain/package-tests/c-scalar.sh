# Generated C for scalar arithmetic and calls: the first fault keeps its
# place in checked C, and release C has the wrapped words.
. "$here/lib.sh"
. "$here/lib-c.sh"

note 'Two casts in a row'
code casts <<'END'
fn convert(x: i64) -> u8
    requires false
{
    let narrow = x as i16;
    narrow as u8
}
fn main() {}
END
both casts
flags='-std=c11 -O2 -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all'
for form in checked release; do
    link casts $form cast CALL=fn_convert
    runs ./casts.$form
    for case in a b c d e f; do
        runs ./casts.$form $case
        [ $form = checked ] || continue
        case $case in a|b) at='let narrow = x as i16;' ;; *) at='narrow as u8' ;; esac
        faulted casts overflow "$at"
    done
done

note 'Signed sums, with and without the overflow builtins of the C compiler'
for width in 32 64; do
    code sums$width <<END
fn combine(a: i$width, b: i$width, c: i$width) -> i$width
    requires false
{
    let first = a + b;
    first - c
}
fn main() {}
END
    both sums$width
    for form in checked release; do
        has sums$width $form 'static inline int mk_signed_sum_overflows('
        for option in -DMK_SUM_TEST_BUILTIN=1 -DMK_SUM_TEST_PORTABLE=1; do
            note "$option"
            flags="$strict -O2 -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all"
            link sums$width $form sum_signs WORD=uint${width}_t WIDTH=$width CALL=fn_combine -- $option
            runs ./sums$width.$form
            for case in p n a b; do
                runs ./sums$width.$form $case
                [ $form = checked ] || continue
                case $case in p|n) at='let first = a + b;' ;; *) at='first - c' ;; esac
                faulted sums$width overflow "$at"
            done
        done
    done
done

note 'Signed products, with and without the overflow builtins of the C compiler'
code products <<'END'
fn twice(a: i64, b: i64, c: i64) -> i64
    requires false
{
    let first = a * b;
    first * c
}
fn main() {}
END
both products
flags='-std=c11 -O2 -fno-wrapv -fsanitize=undefined -fno-sanitize-recover=all'
for form in checked release; do
    for option in -DMK_MUL_TEST_BUILTIN=1 -DMK_MUL_TEST_PORTABLE=1; do
        note "$option"
        link products $form product CALL=fn_twice -- $option
        runs ./products.$form
        for case in a b; do
            runs ./products.$form $case
            [ $form = checked ] || continue
            case $case in a) at='let first = a * b;' ;; *) at='first * c' ;; esac
            faulted products overflow "$at"
        done
    done
done

# The driver counts the calls of three functions: a call of a pure function
# with the same unchanged inputs runs once. An S is written for each scan.
note 'Calls that are reused'
code predicate io < "$fixtures/predicate.mkt"
both predicate
flags='-std=c11 -O2 -fsanitize=address,undefined -fno-sanitize-recover=all'
for form in checked release; do
    {
        echo 'static unsigned scans, observations, changes;'
        awk 'NR == FNR { id[$2] = $3; next }
            { print }
            /^static .* \{$/ {
                if (index($0, " " id["fn_scan"] "(")) { print "    ++scans;\n    fputc(\047S\047, stdout);"; n++ }
                if (index($0, " " id["fn_observable"] "(")) { print "    ++observations;"; n++ }
                if (index($0, " " id["fn_change"] "(")) { print "    ++changes;"; n++ }
            }
            END { exit n != 3 }' predicate.names predicate.$form.c
    } > counted
    mv counted predicate.$form.c
    link predicate $form predicate BATCH=fn_batch KEYS=fn_keys WRITE_BETWEEN=fn_write_between READ_EFFECTS=fn_read_effects \
        EFFECTS=fn_effects REINITIALIZED=fn_reinitialized DIRECT=fn_scan BEFORE=fn_before
    for case in all keys write effects io local; do runs ./predicate.$form $case; done
    [ $form = checked ] || continue
    runs ./predicate.checked direct
    faulted predicate bounds 'data[data.len()]'
    runs ./predicate.checked fault
    faulted predicate bounds 'data[data.len()]'
    runs ./predicate.checked prior
    faulted predicate div_zero 'let count = 9usize / divisor;'
done

# One result of an array is used: release C has a body without the other.
note 'A call whose result is an array of which one element is used'
lanes() { # NAME
    library "$1" <<'END'
fn mix(x: u32) -> u32 {
    let a = (x *% 739) ^ (x >> 7);
    let b = (a +% 167) *% (a ^ 303);
    (b >> 3) ^ ((b +% x) *% 109)
}
fn pair(x: u32) -> [u32; 2] { [mix(x), mix(x +% 17)] }
fn left(x: u32) -> u32 { let one = pair(x); let two = one; two[0] }
fn right(x: u32) -> u32 { let one = pair(x); one[1] }
fn both(x: u32) -> u32 { let one = pair(x); one[0] ^ one[1] }
fn dynamic(x: u32, at: usize) -> u32 requires false { let one = pair(x); one[at] }
fn escape(x: u32) -> [u32; 2] { pair(x) }
fn choose(x: u32, first: bool) -> u32 {
    let one = pair(x);
    if first { one[0] } else { one[1] }
}
fn main() {}
END
}
lanes lanes
both lanes
count lanes release mk_project_fn ' = mk_project_fn'
count lanes checked mk_project_fn
flags='-O3 -std=c11 -Wall -Werror'
link lanes release lanes
runs ./lanes.release
near() { # NAME FROM TO
    lanes "$1"
    once "$1/src/code.mkt" "$2" "$3"
    emit "$1" release
    note "$(echo "$3" | head -1)"
    count "$1" release mk_project_fn
}
near lanes-shared '[mix(x), mix(x +% 17)]' 'let shared = mix(x); [shared, shared]'
near lanes-cheap '[mix(x), mix(x +% 17)]' '[x +% 1, x +% 2]'
near lanes-branch '[mix(x), mix(x +% 17)]' 'if x == 0 { [0, 1] } else { [mix(x), mix(x +% 17)] }'
near lanes-inline 'fn pair' '#[inline(always)] fn pair'
near lanes-many 'fn escape(' 'fn extra0(x: u32) -> u32 { let a = pair(x); a[0] }
fn extra1(x: u32) -> u32 { let a = pair(x); a[0] }
fn extra2(x: u32) -> u32 { let a = pair(x); a[0] }
fn escape('

note 'Tables of constants'
tables() { # NAME
    library "$1" <<'END'
const LUT: [u32; 8] = [11, 22, 33, 44, 55, 66, 77, 88];
fn first(i: usize) -> u32 requires false { let words = LUT; words[i] }
fn again(i: usize) -> u32 requires false { let other = LUT; other[i] }
fn copy(out: &mut [u32; 8], end: usize) requires false {
    let words = LUT;
    let mut i = 0usize;
    while i < end invariant i <= end decreases end - i {
        out[i] = words[i];
        i += 1;
    }
}
fn main() {}
END
}
declaration='static const mk_a8_uint32_t mk_table'
tables tables
both tables
tables more
cat >> more/src/code.mkt <<'END'
fn different(i: usize) -> u32 requires false { let other: [u32; 8] = [11,22,33,44,55,66,77,89]; other[i] }
fn signed(i: usize) -> i32 requires false { let other: [i32; 8] = [11,22,33,44,55,66,77,88]; other[i] }
END
both more
flags='-O3 -std=c11 -Wall -Werror'
for form in checked release; do
    count tables $form "$declaration"
    has tables $form 'mk_bulk_copy32('
    count more $form "$declaration"
    cp more.$form.c before
    emit more $form
    cmp -s before more.$form.c || note "MISMATCH: another text the second time"
    link tables $form tables
    runs ./tables.$form
    runs ./tables.$form bounds
    [ $form = release ] || faulted tables bounds 'words[i]'
done
owned() { # NAME TEXT
    echo "$2" | library "$1"
    emit "$1" release
    note "$2"
    count "$1" release mk_table
}
values='[11, 22, 33, 44, 55, 66, 77, 88]'
owned table-write "fn get(i: usize) -> u32 requires false { let mut x: [u32; 8] = $values; x[0] = 123; x[i] }"
owned table-value 'fn get(i: usize, a: u32) -> u32 requires false { let x = [a,22,33,44,55,66,77,88]; x[i] }'
owned table-loan "fn read(x: &[u32; 8]) -> u32 { x[0] } fn get(i: usize) -> u32 requires false { let x: [u32; 8] = $values; x[i] +% read(&x) }"
owned table-result "fn get(i: usize) -> [u32; 8] requires false { let x: [u32; 8] = $values; let unused = x[i]; x }"
owned table-small 'fn get(i: usize) -> u32 requires false { let x: [u32; 2] = [1,2]; x[i] }'
