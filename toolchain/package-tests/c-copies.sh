# Generated C that adds, copies and fills the elements of slices in groups,
# with the partial writes and the first fault of the loop as it was written.
. "$here/lib.sh"
. "$here/lib-c.sh"
plain='-std=c11 -O2 -fsanitize=address,undefined'

note 'Sums of narrow elements'
code sum <<'END'
fn sum(data: &[u8], start: usize, end: usize, seed: u64) -> u64
    requires false
{
    let mut total = seed;
    let mut i = start;
    while i < end
        decreases end - i
    {
        total += data[i] as u64;
        i += 1;
    }
    total
}
fn main() {}
END
variant sum sum-wrap 'total += data[i] as u64' 'total = total +% (data[i] as u64)'
flags=$plain
for name in sum sum-wrap; do
    both $name
    for form in checked release; do
        has $name $form partial_sum
        link $name $form sum_bytes SUM=fn_sum
        runs ./$name.$form
        for case in bounds ordered group; do runs ./$name.$form $case; done
    done
done
narrow() { # NEW_NAME TEXT NEW_TEXT
    variant sum "$1" "$2" "$3"
    both "$1"
    note "$3"
    has "$1" checked partial_sum
}
narrow sum-index 'data[i]' 'data[start]'
narrow sum-minus 'total += data[i] as u64' 'total -= data[i] as u64'
narrow sum-more 'total += data[i] as u64' 'total += data[i] as u64 + 1'
narrow sum-stride 'i += 1' 'i += 2'
narrow sum-read 'i += 1' 'let unused = data[start]; i += 1'
for bits in 8 16 32; do narrow sum-$bits '&[u8]' "&[u$bits]"; has sum-$bits release partial_sum; done

note 'Copies in both directions on shared storage'
back='fn back(data: &mut [u8], low: usize, high: usize, dst: usize, src: usize) -> usize requires false {
    let mut i = high;
    while i > low invariant low <= i <= high decreases i - low {
        i -= 1;
        data[i + dst] = data[i + src];
    }
    i
}'
front='fn front(data: &mut [u8], low: usize, high: usize, dst: usize, src: usize) -> usize requires false {
    let mut i = low;
    while i < high invariant low <= i <= high decreases high - i {
        data[i + dst] = data[i + src];
        i += 1;
    }
    i
}'
# The text of a function with replacements, given as sed commands.
text() { printf '%s\n' "$1" | sed "$2"; }
{ text "$back" ''; text "$front" ''; text "$back" 's/fn back/fn back32/; s/u8/u32/'; text "$front" 's/fn front/fn front32/; s/u8/u32/'; echo 'fn main() {}'; } | code moves
both moves
flags="$plain -fno-sanitize-recover=all -include $fixtures/c/observe.h"
for form in checked release; do
    has moves $form '&& mk_bulk_copy8(' '&& mk_bulk_backcopy8(' '&& mk_bulk_copy32(' '&& mk_bulk_backcopy32('
    swap moves $form moves '__builtin_memmove(' 'observed_move('
    swap moves $form ordered '&& mk_bulk_' '&& 0 && mk_bulk_'
    for name in moves ordered; do link $name $form copy_order BACK32=fn_back32 FRONT32=fn_front32 BACK=fn_back FRONT=fn_front; done
    runs ./moves.$form
    for case in down-overflow back-bounds forward-dst read-bounds; do
        alike ./moves.$form ./ordered.$form $case
        octets
    done
done
down() { # NAME SED
    { text "$back" "$2"; echo 'fn main() {}'; } | code "$1"
    both "$1"
    for form in checked release; do has "$1" $form '&& mk_bulk_backcopy'; done
}
down back-stride 's/i -= 1/i -= 2/'
down back-guard 's/while i > low/while i >= low/'
down back-late 's/^        i -= 1;$//; s/data\[i + src\];/data[i + src]; i -= 1;/'
down back-cursor 's/i -= 1;/i -= 1; i = low;/'

note 'Maps and fills from the last element to the first'
{
    text "$back" 's/fn back/fn map/; s/= data\[i + src\];/= (data[i + src] +% 191u8) ^ 85u8;/'
    text "$back" 's/fn back/fn fill/; s/data: &mut \[u8\]/data: \&mut [u32]/; s/src: usize/value: u32/; s/= data\[i + src\];/= value;/'
    text "$back" 's/fn back/fn checked/; s/u8/u16/; s/= data\[i + src\];/= data[i + src] + 1;/'
    echo 'fn main() {}'
} | code maps
both maps
for form in checked release; do
    has maps $form '&& mk_bulk_map8_' '&& mk_bulk_fill32(' '&& mk_bulk_map16_'
    awk '{ print } /^static void mk_bulk_/ && /_chunk\(/ { print "observed_chunk();"; n++ } END { exit n == 0 }' maps.$form.c > swapped
    mv swapped maps.$form.c
    link maps $form map_fill MAP=fn_map FILL=fn_fill CHECKED=fn_checked
    runs ./maps.$form
    runs ./maps.$form overflow
done

note 'Fills of words with equal bytes'
for bits in 16 32 64; do
    cat <<END
fn fill$bits(data: &mut [u$bits], start: usize, end: usize, value: u$bits) -> usize requires false {
    let mut i = start;
    while i < end invariant start <= i <= end decreases end - i {
        data[i] = value;
        i += 1;
    }
    i
}
END
done > fills.mkt
echo 'fn main() {}' >> fills.mkt
code fills < fills.mkt
both fills
for form in checked release; do
    swap fills $form fills '__builtin_memset(' 'observed_fill('
    link fills $form word_fill
    runs ./fills.$form
    runs ./fills.$form bounds
    [ $form = release ] || faulted fills bounds 'data[i]' 2
done
