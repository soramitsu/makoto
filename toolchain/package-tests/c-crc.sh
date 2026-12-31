# Generated C for the checksums of the library norito: the loop is replaced by
# the checksum of the runtime, alone and together with a copy of the same
# bytes. Values, writes and faults stay those of the source.
. "$here/lib.sh"
. "$here/lib-c.sh"
library=$root/libraries/norito/src
chosen='return mk_crc64_xz('
flags='-std=c11 -O2'
counted="$flags -include $fixtures/c/observe.h"
{
    between "$library/frame.spec.mkt" 'const CRC_NIBBLE' '// The frame model'
    between "$library/frame.mkt" 'fn crc64_xz' 'fn write_word(' | open_domain
} > checksum
# The checksum and more functions, whose text is standard input.
digest() { # NAME [CAPABILITY]
    { cat checksum; open_domain; } | code "$@"
    grep -q '^fn main(' "$1/src/main.mkt" || echo 'fn main() {}' >> "$1/src/main.mkt"
}

note 'The loop is known by its operations'
digest plain < /dev/null
both plain
has plain checked "$chosen"
has plain release "$chosen"
digest renamed < /dev/null
text=renamed/src/main.mkt
once $text 'data: &[u8], start: usize, end: usize' 'end: usize, data: &[u8], start: usize'
edit $text '(crc >> 4) ^ table[(crc & 15) as usize]' 'table[(15 & crc) as usize] ^ (crc >> 4)'
once $text 'crc ^= data[i] as u64;' 'let byte = data[i] as u64; crc = byte ^ crc;'
edit $text 'requires start <= end <= data.len()' ''
edit $text 'ensures result == checksum(data, start as int, end as int)' ''
edit $text 'invariant !crc == checksum(data, start as int, i as int)' ''
edit $text crc state
edit $text CRC_NIBBLE WORDS
edit $text data buffer
edit $text table lookup
both renamed
has renamed checked "$chosen"
has renamed release "$chosen"
unlike() { # NEW_NAME TEXT NEW_TEXT
    digest "$1" < /dev/null
    first "$1/src/main.mkt" "$2" "$3"
    emit "$1" checked
    has "$1" checked "$chosen"
}
unlike crc-table 0x64b62bcaebc387a1 0x64b62bcaebc387a0
unlike crc-initial u64::MAX 0u64
unlike crc-start 'let mut i = start' 'let mut i = 0usize'
unlike crc-end 'while i < end' 'while i <= end'
unlike crc-index 'data[i]' 'data[start]'
unlike crc-or 'crc ^=' 'crc |='
unlike crc-shift 'crc >> 4' 'crc >> 3'
unlike crc-once 'crc = (crc >> 4) ^ table[(crc & 15) as usize];' ''
unlike crc-mask 'crc & 15' 'crc & 7'
unlike crc-stride 'i += 1' 'i += 2'
unlike crc-final '    !crc
}' '    crc
}'
unlike crc-fault 'i += 1;' 'let extra = 1usize / (end - i - 1); i += 1;'

note 'Empty ranges and ranges outside of the slice'
# The scalar control has one more operation, after the subscript.
for range in '1 10 0x995dc9bbdf1939fa' '12 12 0' '12 11 0' '8 12 0'; do
    # The three words have no blanks.
    # shellcheck disable=SC2086
    set -- $range
    digest range <<END
fn entry() -> u8 {
    let bytes = b"_123456789";
    let crc = crc64_xz(&bytes, $1, $2);
    if crc == $3 { 0 } else { 1 }
}
END
    variant range scalar 'i += 1;' 'i += 1; let discarded = i / 1;'
    note "$1..$2"
    for name in range scalar; do
        emit $name checked
        has $name checked "$chosen"
        link $name checked entry
    done
    alike ./range.checked ./scalar.checked
done
faulted range bounds 'data[i]'

note 'A write through a loan of a loan'
code loans <<'END'
fn write(bytes: &mut [u8]) requires false {
    bytes[bytes.len() - 1] = 19;
}
fn read(bytes: &[u8]) -> u8 requires false {
    bytes[bytes.len() - 1]
}
fn forward(bytes: &mut [u8]) -> u8 requires false {
    write(&mut bytes);
    read(&bytes)
}
fn entry() -> u8 requires false {
    let mut a = [2u8, 3u8, 5u8];
    let observed = forward(&mut a);
    if observed == 19 && a[0] == 2 && a[2] == 19 { 0 } else { 1 }
}
fn main() {}
END
emit loans checked
has loans checked 'mk_slice_uint8_t view0 = *v0;'
link loans checked entry
runs ./loans.checked

note 'A copy and then the checksum of the same bytes'
joined=' && mk_crc64_try_copy('
transfer='fn transfer(data: &mut [u8], at: usize, start: usize, end: usize, from: usize, to: usize) -> u64 {
    let mut i = start;
    while i < end invariant i <= end decreases end - i {
        data[at + i] = data[i];
        i += 1;
    }
    crc64_xz(&data, from, to)
}'
apart() { variant "$1" "$2" '    crc64_xz(&data, from, to)' '    let saved = start; crc64_xz(&data, from, to)'; }
# Within one slice, with offsets, with an overlap, the same range, other
# bytes, and nothing at all.
for range in '8, 0, 8, 0, 8' '4, 2, 5, 2, 5' '1, 0, 8, 0, 8' '0, 1, 9, 1, 9' '8, 0, 8, 1, 6' '0, 7, 6, 9, 9'; do
    { echo "$transfer"; cat <<END; } | digest copy io
fn entry() -> u8 uses io {
    let mut bytes: [u8; 16] = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15];
    let crc = transfer(&mut bytes, $range);
    print_uint(crc); println();
    let mut i: usize = 0;
    while i < 16 invariant i <= 16 decreases 16 - i {
        print_uint(bytes[i] as u64); print_str(" "); i += 1;
    }
    println();
    0
}
END
    apart copy apart
    note "$range"
    for form in checked release; do
        for name in copy apart; do
            emit $name $form
            has $name $form "$joined"
            link $name $form entry
        done
        alike ./copy.$form ./apart.$form
    done
done
# The two last bytes of the driver are outside of the slice. It writes all of
# them when the program ends, also after a fault: two bytes and then the
# fault, an overlap that repeats one byte, and four bytes before the checksum
# reads outside.
echo "$transfer" | digest prefix
apart prefix prefix-apart
for name in prefix prefix-apart; do emit $name checked; has $name checked "$joined"; done
for range in '14, 0, 4, 0, 4' '1, 13, 16, 13, 16' '8, 0, 4, 14, 17'; do
    note "$range"
    for name in prefix prefix-apart; do link $name checked crc_prefix "TEST_CALL_ARGS=$range"; done
    alike ./prefix.checked ./prefix-apart.checked
    octets
done

note 'A copy in one function and the checksum in another one'
forwarded='struct Input { bytes: [u8; 256] }

fn transfer(src: &[u8], out: &mut [u8], n: usize) {
    let mut i: usize = 0;
    while i < n invariant i <= n decreases n - i {
        out[3 + i] = src[i];
        i += 1;
    }
}
fn stage(input: &Input, n: usize, out: &mut [u8]) {
    out[2] = 42;
    transfer(&input.bytes, &mut out, n);
}
fn touch(out: &mut [u8]) { out[3] = out[4] + 1; }
fn finish(out: &mut [u8], which: u8, n: usize) -> u64 {
    if which == 1 { return 17; }
    if which == 2 { touch(&mut out); }
    if which == 3 { out[4] = 13; }
    if which == 4 && out[3] != 7 { return 18; }
    if which == 5 { return crc64_xz(&out, 2, n + 2); }
    if which == 6 { return crc64_xz(&out, 1, 1); }
    if which == 7 { return crc64_xz(&out, 1, n + 4); }
    crc64_xz(&out, 1, n + 3)
}
fn pair(input: &Input, out: &mut [u8], n: usize, which: u8) -> u64 {
    stage(&input, n, &mut out);
    finish(&mut out, which, n)
}'
{ echo "$forwarded"; cat <<'END'; } | digest held
fn entry() -> u8 {
    let input = Input { bytes: [7u8; 256] };
    let mut which: u8 = 0;
    while which < 8 invariant which <= 8 decreases 8 - which {
        let mut out = [99u8; 260];
        let got = pair(&input, &mut out, 256, which);
        let mut reference = [99u8; 260];
        stage(&input, 256, &mut reference);
        let expected = finish(&mut reference, which, 256);
        if got != expected || out != reference { return 1; }
        which += 1;
    }
    let mut empty = [99u8; 3];
    let got = pair(&input, &mut empty, 0, 0);
    let expected = crc64_xz(&empty, 1, 3);
    if got == expected && empty[2] == 42 { 0 } else { 2 }
}
END
both held
for form in checked release; do
    has held $form 'mk_hold_copy(pending,' 'return mk_consume_copy(pending,'
    for option in -DMK_CRC64_TEST_NATIVE=1 -DMK_CRC64_TEST_PORTABLE=1; do
        note "$option"
        link held $form entry -- $option
        runs ./held.$form
    done
done
{ echo "$forwarded"; cat <<'END'; } | digest short
fn entry() -> u8 {
    let input = Input { bytes: [7u8; 256] };
    let mut out = [99u8; 259];
    let got = pair(&input, &mut out, 256, 7);
    got as u8
}
END
emit short checked
link short checked entry
runs ./short.checked
faulted short bounds 'data[i]'
has short checked 'mk_pending_copy pair'
variant short local 'transfer(&input.bytes, &mut out, n);' 'let temporary = [5u8; 256]; transfer(&temporary, &mut out, n);'
emit local checked
has local checked 'mk_pending_copy pair'

note 'Two copies and then a division'
digest twice <<'END'
fn part(out: &mut [u8], at: usize, src: &[u8], n: usize) {
    let mut i: usize = 0;
    while i < n invariant i <= n decreases n - i {
        out[at + i] = src[1 + i];
        i += 1;
    }
}
fn two(out: &mut [u8], src: &[u8]) {
    part(&mut out, 0, &src, 2);
    part(&mut out, 2, &src, 2);
}
fn divide(n: usize) -> usize requires false { 4 / n }
fn read(out: &[u8], n: usize) -> u64 {
    let end = divide(n);
    crc64_xz(&out, 0, end)
}
fn both(src: &[u8], out: &mut [u8], n: usize) -> u64 {
    two(&mut out, &src);
    read(&out, n)
}
END
emit twice checked
has twice checked mk_pending_fault_
swap twice checked twice 'return mk_crc64_prefix_copy(' '++hits; return mk_crc64_prefix_copy('
flags=$counted
# The last number counts the checksums that were made with a copy.
for divisor in 1 0; do
    link twice checked crc_twice DIVISOR=$divisor
    note "divisor $divisor"
    runs ./twice.checked
    octets
done
faulted twice div_zero '4 / n'

note 'A copy that is moved before its checksum'
digest moved <<'END'
fn write_body(dst: &mut [u8], src: &[u8]) {
    let mut i: usize = 0;
    while i < src.len() invariant i <= src.len() decreases src.len() - i {
        dst[4 + i] = src[i];
        i += 1;
    }
}
fn backpatch(dst: &mut [u8], shift: usize, probe: usize) {
    let mut i: usize = 12;
    while i > 1 invariant i <= 12 decreases i {
        i -= 1;
        dst[shift + i] = dst[i];
    }
    dst[probe] = dst[probe] ^ 63;
}
fn encode(dst: &mut [u8], src: &[u8], shift: usize, probe: usize) -> u64 {
    let end = 12 + shift;
    write_body(&mut dst, &src);
    backpatch(&mut dst, shift, probe);
    crc64_xz(&dst, 0, end)
}
END
emit moved checked
has moved checked '&& mk_shift_pending(pending,'
swap moved checked moved 'p->dst = out + prefix;' '++shifted; p->dst = out + prefix;'
swap moved checked moved 'return mk_crc64_prefix_copy(' '++fused; return mk_crc64_prefix_copy('
# The shift, the byte that changes, and how often each path has to run: a
# byte before the copy twice, one inside of it, a shift that is too large, a
# first write that faults, and a late fault.
for case in '1 0 1 1' '3 3 1 1' '2 6 1 0' '4 0 0 0' '7 0 0 0' '2 17 1 0'; do
    # shellcheck disable=SC2086
    set -- $case
    link moved checked crc_shift SHIFT=$1 PROBE=$2 SHIFTED=$3 FUSED=$4
    note "shift $1, probe $2"
    runs ./moved.checked
done
flags='-std=c11 -O2'

note 'A checksum on one path only'
digest paths <<'END'
fn fill(out: &mut [u8], src: &[u8]) {
    let mut i: usize = 0;
    while i < src.len() invariant i <= src.len() decreases src.len() - i {
        out[i] = src[i];
        i += 1;
    }
}
fn observe(out: &mut [u8]) -> u8 {
    let before = out[1];
    out[1] = before + 1;
    before
}
fn finish(out: &mut [u8], skip: bool, end: usize) -> u64 {
    if !skip {
        let sum = crc64_xz(&out, 0, end);
        let seen = observe(&mut out);
        return sum ^ (seen as u64);
    }
    let seen = observe(&mut out);
    seen as u64
}
fn encode(out: &mut [u8], src: &[u8], skip: bool, end: usize) -> u64 {
    fill(&mut out, &src);
    finish(&mut out, skip, end)
}
fn entry() -> u8 {
    let input = [3u8,7,11];
    let mut out = [31u8; 3];
    let empty = encode(&mut out, &input, false, 0);
    if empty != 7 || out != [3u8,8,11] { return 1; }
    out = [42u8; 3];
    let skipped = encode(&mut out, &input, true, 3);
    if skipped != 7 || out != [3u8,8,11] { return 2; }
    out = [53u8; 3];
    let used = encode(&mut out, &input, false, 3);
    let sum = crc64_xz(&input, 0, 3);
    if used == (sum ^ 7) && out == [3u8,8,11] { 0 } else { 3 }
}
END
both paths
for form in checked release; do
    # In the function that waits for the checksum, the call after it is an
    # ordinary one and the call on the other path is not.
    awk 'NR == FNR { id[$2] = substr($3, 6); next }
        index($0, "static uint64_t mk_pending_read_" id["fn_finish"] "_0(") == 1 { seen++ }
        seen == 2 && /^}$/ { exit }
        seen == 2 { if (index($0, "= mk_fn" id["fn_observe"] "(")) plain++; if (index($0, "= mk_pending_read_" id["fn_observe"] "_0(")) held++ }
        END { print plain + 0 " ordinary and " held + 0 " waiting calls" }' paths.names paths.$form.c > calls
    note "$form: $(cat calls)"
    link paths $form entry
    runs ./paths.$form
done

note 'The checksum of the names'
chosen='return mk_crc16_ccitt('
{
    between "$library/literal.spec.mkt" 'spec fn bits' 'spec fn hex_digit'
    between "$library/literal.mkt" 'fn prefix_crc' 'pub fn checksum(' | open_domain
} | sed 's/literal::crc(/main::crc(/g' > names
{ cat names; echo 'fn main() {}'; } | code names16
variant names16 names16-renamed prefix_crc digest_bytes
for change in prefix: prefix. 'prefix['; do variant names16-renamed names16-renamed "$change" "bytes${change#prefix}"; done
for name in names16 names16-renamed; do
    both $name
    has $name checked "$chosen"
    has $name release "$chosen"
done
other16() { # NEW_NAME TEXT NEW_TEXT
    variant names16 "$1" 'fn main() {}' 'fn main() {}'
    first "$1/src/main.mkt" "$2" "$3"
    emit "$1" checked
    has "$1" checked "$chosen"
}
other16 ccitt-initial 'let mut crc: u16 = 0xffff' 'let mut crc: u16 = 0'
other16 ccitt-polynomial 'crc ^= 0x1021' 'crc ^= 0x1020'
other16 ccitt-bits 'while bit < 8' 'while bit < 7'
other16 ccitt-direction 'crc = crc <<% 1' 'crc = crc >> 1'
other16 ccitt-branch 'if high {' 'if !high {'
other16 ccitt-fault 'i += 1;' 'let extra = 1usize / (end - i - 1); i += 1;'
for end in 0 9 10; do
    { cat names; cat <<END; } | code ccitt
fn entry() -> u8 requires false {
    let buf = b"123456789";
    let value = prefix_crc(&buf, $end);
    if value == 0x29b1 || value == 0xffff { 0 } else { 1 }
}
fn main() {}
END
    emit ccitt checked
    variant ccitt source 'fn main() {}' 'fn main() {}'
    emit source checked
    link ccitt checked entry
    link source checked entry -- -DMK_CCITT_TEST_SOURCE=1
    note "$end bytes"
    alike ./ccitt.checked ./source.checked
done
faulted ccitt bounds 'prefix[i]'
