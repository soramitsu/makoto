# Generated C that compares slices: groups of elements give the result, the
# first fault and no read past the end that the loop as it was written has.
. "$here/lib.sh"
. "$here/lib-c.sh"
plain='-std=c11 -O2 -fsanitize=address,undefined'

note 'Comparison of two streams'
compare() { # NAME
    code "$1" <<'END'
struct Span { start: usize }
fn compare(left: &[u8], right: &[u8], span: Span, start: usize, end: usize) -> usize
    requires false
{
    let mut i = start;
    while i < end
        decreases end - i
    {
        if left[span.start + i] != right[i] { return 777; }
        i += 1;
    }
    i
}
fn main() {}
END
}
compare compare
both compare
flags=$plain
for form in checked release; do
    has compare $form 'uint64_t different ='
    link compare $form compare_bytes CALL=fn_compare
    for case in '' bounds overflow; do
        # An empty case is no argument.
        # shellcheck disable=SC2086
        runs ./compare.$form $case
        [ "$form$case" != checkedbounds ] || faulted compare bounds 'left[span.start + i]'
        [ "$form$case" != checkedoverflow ] || faulted compare overflow 'span.start + i'
    done
done
loop() { # NEW_NAME TEXT NEW_TEXT
    variant compare "$1" "$2" "$3"
    emit "$1" release
    note "$3"
    has "$1" release 'uint64_t different ='
}
loop compare-index 'right[i]' 'right[start]'
loop compare-order '!= right' '< right'
loop compare-return 'return 777' 'return start'
loop compare-stride 'i += 1' 'i += 2'
loop compare-read 'i += 1' 'let copied = left[0]; i += 1'

note 'Comparison of words of each type'
flags="$strict -O2 $checks -D_GNU_SOURCE -D_DARWIN_C_SOURCE -include sys/mman.h -include unistd.h"
for type in u8 i8 u16 i16 u32 i32 u64 i64 usize; do
    case $type in usize) word=uint64_t ;; *) word=uint${type#?}_t ;; esac
    for value in 777 i; do
        name=compare-$type-$value
        variant compare "$name" u8 $type
        edit "$name/src/main.mkt" 'return 777' "return $value"
        both "$name"
        case $value in i) expected='EXPECTED(i,n)=(i)' ;; *) expected='EXPECTED(i,n)=((i)<(n)?777:(i))' ;; esac
        for form in checked release; do
            has "$name" $form 'uint64_t different = 0;'
            link "$name" $form compare_words "mk_slice_WORD=mk_slice_$word" WORD=$word CALL=fn_compare "$expected"
            runs "./$name.$form"
            for case in l r o; do
                runs "./$name.$form" $case
                [ $form = checked ] || continue
                case $case in
                    l) faulted "$name" bounds 'left[span.start + i]' ;;
                    r) faulted "$name" bounds 'right[i]' ;;
                    o) faulted "$name" overflow 'span.start + i' ;;
                esac
            done
        done
    done
done

note 'Comparison of an array with a slice'
variant compare compare-fixed 'left: &[u8]' 'left: &[i32; 65]'
variant compare-fixed compare-fixed 'right: &[u8]' 'right: &[i32]'
variant compare-fixed compare-fixed 'return 777' 'return i'
both compare-fixed
flags="$strict -O2 -fsanitize=address,undefined"
for form in checked release; do
    has compare-fixed $form 'if (different) break;'
    link compare-fixed $form compare_fixed CALL=fn_compare
    runs ./compare-fixed.$form
done
