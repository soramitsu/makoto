# Generated C for scans: the search for a delimiter, the count of a byte and
# the check of UTF-8 text give the position, the count and the first fault of
# the loop as it was written.
. "$here/lib.sh"
. "$here/lib-c.sh"
pages='-D_GNU_SOURCE -D_DARWIN_C_SOURCE -include sys/mman.h -include unistd.h'
delimiter='uint64_t delimiter ='
hit='uint8_t word_hit = 0;'

note 'The first delimiter'
code search <<'END'
fn find(data: &[u8], start: usize, end: usize, needle: u8) -> usize
    requires false
{
    let mut i = start;
    while i < end
        invariant start <= i <= end
        decreases end - i
    {
        let byte = data[i];
        if byte == needle { return i; }
        i += 1;
    }
    i
}
fn line(data: &[u8], start: usize) -> usize
    requires false
{
    let mut i = start;
    while i < data.len()
        invariant start <= i <= data.len()
        decreases data.len() - i
    {
        let byte = data[i];
        i += 1;
        if byte == 10 { return i; }
    }
    i
}
fn main() {}
END
both search
for form in checked release; do
    count search $form "$delimiter"
    flags="-std=c11 -O2 -fsanitize=address,undefined $pages"
    link search $form scan_bytes FIND=fn_find LINE=fn_line
    runs ./search.$form
    runs ./search.$form out-of-range
    [ $form = release ] || faulted search bounds 'data[i]'
done
# A change of the first of the two functions. FROM and TO are more than a line.
changed() { # NAME NEW_NAME FROM TO [FROM TO]
    variant "$1" "$2" 'fn main() {}' 'fn main() {}'
    first=$2
    shift 2
    while [ "$#" -gt 0 ]; do once "$first/src/main.mkt" "$1" "$2"; shift 2; done
}
line_break='
'
kept() { # NEW_NAME FROM TO [FROM TO]
    changed search "$@"
    emit "$1" release
    count "$1" release "$delimiter" "$hit"
}
kept search-value 'byte == needle' 'byte == needle +% 1'
kept search-index "let byte = data[i];$line_break        if" "let byte = data[start];$line_break        if"
kept search-stride "return i; }$line_break        i += 1;" "return i; }$line_break        i += 2;"
kept search-cursor 'if byte == needle' 'i += 1; if byte == needle'
kept search-change "let mut i = start;$line_break    while i < end" "let mut delimiter = needle; let mut i = start;$line_break    while i < end" \
    'if byte == needle' 'delimiter = delimiter +% 1; if byte == delimiter'

note 'The first byte that differs'
code mismatch <<'END'
fn find(data: &[u8], start: usize, end: usize, pad: u8) -> usize requires false {
    let mut i = start;
    while i < end decreases end - i {
        if data[i] != pad { return i; }
        i += 1;
    }
    i
}
fn line(data: &[u8], start: usize) -> usize requires false {
    let mut i = start;
    while i < data.len() decreases data.len() - i {
        let byte = data[i];
        i += 1;
        if byte != 129 { return i; }
    }
    i
}
fn main() {}
END
changed mismatch opposite "if data[i] != pad { return i; }$line_break        i += 1;" 'if data[i] == pad { i += 1; } else { return i; }'
flags="$strict -O2 -fsanitize=address,undefined $pages"
for name in mismatch opposite; do
    both $name
    for form in checked release; do
        count $name $form "$delimiter"
        link $name $form scan_mismatch FIND=fn_find LINE=fn_line
        runs ./$name.$form
        for case in past_end start_outside; do
            runs ./$name.$form $case
            [ $form = release ] || faulted $name bounds 'data[i]'
        done
    done
done
unlike() { # NEW_NAME TEXT NEW_TEXT
    variant mismatch "$1" "$2" "$3"
    emit "$1" release
    count "$1" release "$delimiter"
}
unlike mismatch-stride 'i += 1;' 'i += 2;'
unlike mismatch-read 'return i;' 'let observed = data[start]; return i;'
unlike mismatch-index 'data[i]' 'data[start]'
unlike mismatch-touch 'i += 1;' 'let touched = data[start]; i += 1;'
variant mismatch mismatch-change 'let mut i = start;' 'let mut different = 0u8; let mut i = start;'
variant mismatch-change mismatch-change 'if data[i] != pad' 'different = different +% pad; if data[i] != different'
emit mismatch-change checked
count mismatch-change checked "$delimiter"

note 'The first word that is equal, or differs'
flags="$strict -O2 $checks $pages"
for type in u16 i16 u32 i32 u64 i64 usize; do
    case $type in usize) word=uint64_t ;; *) word=uint${type#?}_t ;; esac
    name=search-$type
    variant search "$name" u8 $type
    variant "$name" "$name" 'byte == 10' 'byte != 10'
    both "$name"
    for form in checked release; do
        count "$name" $form "$hit"
        link "$name" $form scan_words "mk_slice_WORD=mk_slice_$word" WORD=$word FIND=fn_find LINE=fn_line
        runs "./$name.$form"
        runs "./$name.$form" invalid
        [ $form = release ] || faulted "$name" bounds 'data[i]'
    done
done
variant search less u8 u32
variant less less 'byte == needle' 'byte < needle'
near() { # NEW_NAME FROM TO [FROM TO]
    changed less "$@"
    emit "$1" checked
    count "$1" checked "$hit"
}
near less-value 'byte < needle' 'byte < needle +% 1'
near less-index "let byte = data[i];$line_break        if" "let byte = data[start];$line_break        if"
near less-read 'if byte < needle' 'let observed = data[start]; if byte < needle'
near less-return "return i; }$line_break        i += 1;" "let observed = data[start]; return i; }$line_break        i += 1;"
near less-change "let mut i = start;$line_break    while i < end" "let mut key = needle; let mut i = start;$line_break    while i < end" \
    'if byte < needle' 'key = key +% 1; if byte < key'

note 'Signed bytes'
variant search signed u8 i8
variant signed signed 'byte == 10' 'byte == -7'
variant signed signed-order 'byte == -7' 'byte < -7'
emit signed-order checked
count signed-order checked "$delimiter" "$hit"
both signed
flags='-std=c11 -O2 -fsanitize=address,undefined'
for form in checked release; do
    count signed $form "$delimiter"
    link signed $form scan_signed FIND=fn_find LINE=fn_line
    runs ./signed.$form
    runs ./signed.$form bad-range
    [ $form = release ] || faulted signed bounds 'data[i]'
done

note 'Scans by order'
flags="$strict -O2 $checks $pages"
for type in u8 i8 u16 i16 u32 i32 u64 i64 usize; do
    case $type in
        usize) word=uint64_t order=uint64_t marker=10 ;;
        i*) word=uint${type#?}_t order=int${type#?}_t marker=-7 ;;
        *) word=uint${type#?}_t order=$word marker=10 ;;
    esac
    name=order-$type
    code "$name" <<END
fn find(data: &[$type], start: usize, end: usize, key: $type) -> usize requires false {
    let mut i = start;
    while i < end decreases end - i {
        if data[i] < key { return i; }
        i += 1;
    }
    i
}
fn line(data: &[$type], start: usize) -> usize requires false {
    let mut i = start;
    while i < data.len() decreases data.len() - i {
        let byte = data[i];
        i += 1;
        if $marker <= byte { return i; }
    }
    i
}
fn any_greater(data: &[$type], start: usize, end: usize, key: $type) -> bool requires false {
    let mut i = start;
    while i < end decreases end - i {
        if key >= data[i] { i += 1; } else { return true; }
    }
    false
}
fn first_at_most(data: &[$type], start: usize, end: usize) -> usize requires false {
    let mut i = start;
    while i < end decreases end - i {
        if data[i] > 10 { i += 1; } else { return i; }
    }
    i
}
fn main() {}
END
    both "$name"
    for form in checked release; do
        count "$name" $form "$hit"
        link "$name" $form scan_order "mk_slice_WORD=mk_slice_$word" WORD=$word ORDER_T=$order MARKER=$marker \
            FIND=fn_find LINE=fn_line ANY=fn_any_greater ATMOST=fn_first_at_most
        runs "./$name.$form"
        runs "./$name.$form" invalid
        [ $form = release ] || faulted "$name" bounds 'data[i]'
    done
done

note 'The number of bytes'
code tally <<'END'
fn tally(data: &[u8], start: usize, end: usize, needle: u8, seed: u8) -> u8
    requires false
{
    let mut n = seed;
    let mut i = start;
    while i < end
        decreases end - i
    {
        if data[i] == needle { n += 1; }
        i += 1;
    }
    n
}
fn main() {}
END
for op in '==' '!=' '<' '<=' '>' '>='; do
    variant tally tally-op '== needle' "$op needle"
    emit tally-op checked
    note "$op"
    has tally-op checked 'uint8_t matches = 0'
done
other_effect() { # NEW_NAME TEXT NEW_TEXT
    variant tally "$1" "$2" "$3"
    emit "$1" release
    has "$1" release 'uint8_t matches = 0'
}
other_effect tally-index 'data[i]' 'data[start]'
other_effect tally-step 'n += 1' 'n += 2'
other_effect tally-stride 'i += 1' 'i += 2'
other_effect tally-read 'n += 1' 'n += 1; let other = data[end]'
other_effect tally-self '== needle' '== n'
variant tally tally-seen 'let mut n = seed;' 'let mut seen = seed; let mut n = seed;'
variant tally-seen tally-seen 'n += 1;' 'n += 1; seen = n;'
once tally-seen/src/main.mkt "$line_break    n$line_break}" "$line_break    seen$line_break}"
emit tally-seen release
has tally-seen release 'uint8_t matches = 0'
flags='-std=c11 -O2 -fsanitize=address,undefined'
for choice in '8 ==' '8 !=' '8 >=' '16 =='; do
    bits=${choice% *} op=${choice#* }
    variant tally tally-runs '== needle' "$op needle"
    variant tally-runs tally-runs 'data: &[u8]' "data: &[u$bits]"
    variant tally-runs tally-runs 'needle: u8' "needle: u$bits"
    both tally-runs
    for form in checked release; do
        note "$op needle, u$bits, $form"
        has tally-runs $form 'matches = 0'
        link tally-runs $form tally TALLY=fn_tally "CMP=$op" WORD=uint${bits}_t SLICE=mk_slice_uint${bits}_t
        runs ./tally-runs.$form
        [ "$op" = '==' ] || continue
        runs ./tally-runs.$form bounds
        [ $form = release ] || faulted tally-runs bounds 'data[i]'
        runs ./tally-runs.$form overflow
        [ $form = release ] || faulted tally-runs overflow 'n += 1;'
    done
done

note 'Counts of words of each type, with a signed counter'
fixed=1
for type in u8 u16 u32 u64 usize i8 i16 i32 i64; do
    case $type in
        usize) bits=64 ;;
        *) bits=${type#?} ;;
    esac
    carrier=uint${bits}_t
    case $type in
        i*) sample=int${bits}_t low=INT${bits}_MIN high=INT${bits}_MAX ;;
        *) sample=$carrier low=0 high=UINT${bits}_MAX ;;
    esac
    # An array and a slice by turns, and the comparison in both directions.
    if [ $fixed = 1 ]; then input="&[$type; 161]" predicate='needle <= data[i]' collection="mk_a161_$carrier data;" fixed=0
    else input="&[$type]" predicate='data[i] >= needle' collection="mk_slice_$carrier data = {storage + 1, 161};" fixed=1; fi
    name=tally-$type
    variant tally "$name" '&[u8]' "$input"
    variant "$name" "$name" 'needle: u8' "needle: $type"
    variant "$name" "$name" 'seed: u8) -> u8' 'seed: i8) -> i8'
    variant "$name" "$name" 'data[i] == needle' "$predicate"
    both "$name"
    for form in checked release; do
        has "$name" $form 'matches = 0'
        link "$name" $form tally_types TALLY=fn_tally "COLLECTION=$collection" SAMPLE=$sample CARRIER=$carrier LOW=$low HIGH=$high
        runs "./$name.$form"
        for case in positive-seed negative-seed; do
            runs "./$name.$form" $case
            [ $form = release ] || faulted "$name" overflow 'n += 1;'
        done
    done
done
variant tally tally-long '&[u8]' '&[i16]'
variant tally-long tally-long 'needle: u8' 'needle: i16'
variant tally-long tally-long 'seed: u8) -> u8' 'seed: usize) -> usize'
both tally-long
for form in checked release; do
    has tally-long $form 'uint16_t matches = 0'
    link tally-long $form tally_long TALLY=fn_tally
    runs ./tally-long.$form
done

# The library simdutf8 checks words of text with one function of the runtime.
note 'Text in UTF-8'
library=$root/libraries/simdutf8/src
chosen='|| mk_utf8_valid('
between "$library/simdutf8.mkt" 'const UTF8_HIGH:' 'pub fn valid_utf8(' | open_domain > words
between "$library/simdutf8.mkt" 'pub fn valid_utf8(' '#[test]' | open_domain > hybrid
awk '/The validator.s exact decision/ { exit } { print }' "$library/simdutf8.spec.mkt" > models
between "$root/examples/scalar-text/src/main.mkt" 'fn accepts(' 'fn main()' | open_domain > scalar
# A program from pieces of text.
utf8() { # NAME FILE ...
    named=$1
    shift
    { cat "$@" models; echo 'fn main() {}'; } | code "$named"
}
known() { both "$1"; count "$1" checked "$chosen"; count "$1" release "$chosen"; }
utf8 words-plain words
known words-plain
# The same functions with other names and in another order, and a function
# that only has the name.
between words 'const UTF8_HIGH:' 'fn equal_byte(' > moved
between words 'fn utf8_words(' '(no such line)' >> moved
between words 'fn utf8_block(' 'fn utf8_words(' >> moved
between words 'fn equal_byte(' 'fn utf8_block(' >> moved
for change in equal_byte=equal_lanes utf8_block=check_lanes utf8_words=accepts_text previous=prior data=input pos=cursor; do
    edit moved "${change%=*}" "${change#*=}"
done
echo 'fn utf8_words(x: &[u8], a: usize, b: usize) -> bool { true }' > name
utf8 words-moved name moved
known words-moved
utf8 text scalar
known text
rule() { # NAME NEW_NAME TEXT NEW_TEXT
    variant "$1" "$2" 'fn main() {}' 'fn main() {}'
    first "$2/src/main.mkt" "$3" "$4"
    known "$2"
}
rule text text-lead 'lead < 0xc2' 'lead < 0xc1'
rule text text-second 'second >= 0x90' 'second > 0x90'
variant text text-answer 'return false;' 'return true;'
known text-answer
utf8 hybrid-plain words hybrid
known hybrid-plain
rule hybrid-plain hybrid-start 'pos - 1, end' 'pos, end'
rule hybrid-plain hybrid-words 'data[pos + 7]' 'data[pos + 6]'
echo 'fn fake(a: u64, b: u64) -> u64 { 0 }' > fake
utf8 words-fake words fake
rule words-fake words-or 'diff & UTF8_LOW' 'diff | UTF8_LOW'
rule words-fake words-shift 'previous >> 48' 'previous >> 40'
rule words-fake words-constant 0x0b0b0b0b0b0b0b0b 0x0c0c0c0c0c0c0c0c
rule words-fake words-start 'let mut previous: u64 = 0;' 'let mut previous: u64 = 1;'
rule words-fake words-index 'data[pos + 3]' 'data[pos + 2]'
rule words-fake words-stride 'pos += 8;' 'pos += 7;'
rule words-fake words-read 'let mut i = end - pos;' 'let mut i = end - pos; let trap = data[end];'
rule words-fake words-order 'utf8_block(tail, previous)' 'utf8_block(previous, tail)'
rule words-fake words-call 'equal_byte(p1, 0xedededededededed)' 'fake(p1, 0xedededededededed)'

# The driver counts the calls of the function of the runtime. With the
# portable form of the C the loop of the source runs instead.
note 'Text in UTF-8 outside of the slice'
flags="-std=c11 -O2 $checks -include $fixtures/c/observe.h"
call='mk_utf8_valid(v0->data + v1, v2 - v1)'
for form in checked release; do
    count words-plain $form "$call"
    swap words-plain $form counted "$call" "(++observed, $call)"
    link counted $form utf8_walk WALK=fn_utf8_words
    mv counted.$form fast.$form
    link counted $form utf8_walk WALK=fn_utf8_words -- -DMK_UTF8_TEST_PORTABLE=1
    mv counted.$form ordinary.$form
    runs ./fast.$form valid
    runs ./ordinary.$form valid
    [ $form = checked ] || continue
    alike ./fast.checked ./ordinary.checked bounds
    faulted words-plain bounds 'data[pos + i]'
    alike ./fast.checked ./ordinary.checked order
    faulted words-plain overflow 'end - pos'
done
