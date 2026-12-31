# Release C for the compression of SHA-256: the instructions of the processor
# replace it only when the source has every operation of the standard, and
# give what the portable C gives.
. "$here/lib.sh"
. "$here/lib-c.sh"
flags='-std=c11 -O3 -Wall -Werror'
portable=-DMK_SHA256_TEST_PORTABLE=1
# This define has no meaning. It keeps the compiler command alike.
native=-DMK_SHA256_TEST_NATIVE=1
block='mk_sha256_block(v0->data, v1->data);'
words='mk_sha256_compress_words(v0->data, v1->data);'
pair='if (!(mk_sha256_available && mk_sha256_pair_words('
octets='if (!(mk_sha256_available && mk_sha256_pair_bytes('
prefix='if (mk_sha256_available && mk_sha256_try_prefix('
bytes='fn joined(a: &mut [u32; 8], x: &[u8; 64], b: &mut [u32; 8], y: &[u8; 64]) {
    compress(&mut a, &x);
    compress(&mut b, &y);
}'
# A library from fixtures, and from standard input.
sha() { # NAME FIXTURE ...
    named=$1
    shift
    { for one do cat "$fixtures/sha256_$one.mkt"; echo; done; cat; } | open_domain | library "$named"
}
# With other text in the place of each TEXT, does release C still have it?
still() { # NAME NEW_NAME LOOK_FOR TEXT NEW_TEXT
    variant "$1" "$2" "$4" "$5"
    emit "$2" release
    note "$5"
    has "$2" release "$3"
}
# Compile with and without the instructions, and compare what the two write.
twice() { # NAME DRIVER BYTES
    link "$1" release "$2" -- $portable
    mv "$1.release" "$1.portable"
    link "$1" release "$2" -- $native
    execute "$log/portable" "./$1.portable"
    [ "$status" = 0 ] || note "MISMATCH: $1.portable ended with status $status"
    execute "$log/native" "./$1.release"
    [ "$status" = 0 ] || note "MISMATCH: $1.release ended with status $status"
    [ "$(wc -c < "$log/portable.out" | tr -d ' ')" = "$3" ] || note "MISMATCH: $1.portable did not write $3 bytes"
    if cmp -s "$log/portable.out" "$log/native.out"; then note "$1: the instructions and the portable C write the same $3 bytes"
    else note "MISMATCH: $1: the instructions and the portable C write other bytes"; fi
}

note 'A block'
sha one block < /dev/null
both one
has one release 'if (mk_sha256_available)' "$block"
has one checked mk_sha256_block
twice one sha_block 8192
variant one renamed rotate_right rot
variant renamed renamed compress apply
emit renamed release
has renamed release 'if (mk_sha256_available)'
variant one unrolled 'while i < 16' '#[unroll] while i < 16'
emit unrolled release
has unrolled release 'if (mk_sha256_available)'
note "$(grep -c '^ *MK_UNROLL_LOOP *$' unrolled.release.c) loops to unroll"
still one one-constant mk_sha256_block 0x428a2f98 0x428a2f99
still one one-rotate mk_sha256_block '32 - bits' '31 - bits'
still one one-schedule mk_sha256_block 'schedule[i - 7]' 'schedule[i - 6]'
still one one-state mk_sha256_block 'state[3] +% d' 'state[3] +% e'

note 'Two blocks of words'
sha two block word_pair < /dev/null
both two
has two release "$pair"
has two checked "$pair"
flags='-std=c11 -O3 -Wall -Werror'
for option in $native $portable; do
    note "$option"
    link two release sha_words -- $option
    runs ./two.release
done
variant two two-renamed compress update
variant two-renamed two-renamed together two
emit two-renamed release
has two-renamed release "$pair"
second='compress_words(&mut b, &x);'
still two two-shared "$pair" "$second" 'compress_words(&mut b, &w); b[0] = 17;'
still two two-same "$pair" "$second" 'compress_words(&mut a, &x);'
still two two-write "$pair" "$second" "b[0] = 0; $second"
still two two-bytes "$pair" 'block[at + 1] = (word >> 16)' 'block[at + 1] = (word >> 8)'
still two two-constant "$pair" 0x428a2f98 0x428a2f99
# Only arguments of the caller can overlap. The last argument says so.
sha local block word_pair <<'END'
fn local_pair(block: &[u32; 16], seed: [u32; 8]) -> u32 {
    let mut left = seed;
    let mut right = seed;
    compress_words(&mut left, &block);
    compress_words(&mut right, &block);
    left[0] ^ right[7]
}
END
emit local release
for last in 1 0; do note "$(grep -F "$pair" local.release.c | grep -c ", $last))) { *$") calls with the last argument $last"; done

note 'Some rounds of a schedule'
sha part block prefix < /dev/null
both part
has part checked mk_sha256_try_prefix
variant part part-renamed compress_prefix advance
variant part-renamed part-renamed rotate_right rot
emit part-renamed release
has part-renamed release "$prefix"
still part part-constant "$prefix" 0x428a2f98 0x428a2f99
still part part-rotate "$prefix" '32 - bits' '31 - bits'
still part part-schedule "$prefix" 'schedule[i - 7]' 'schedule[i - 6]'
still part part-result "$prefix" '[a, b, c, d, e, f, g, h]' '[a, b, c, d, e, f, h, g]'
still part part-count "$prefix" 'while i < count' 'while i < 16'

note 'Other spellings of the same operations'
sha all block word_pair prefix < /dev/null
both all
alternative() { # NAME NEW_NAME
    variant "$1" "$2" '(word >> bits) | (word <<% (32 - bits))' '(word <<% (32 -% bits)) ^ (word >> bits)'
    while IFS='@' read -r from to; do variant "$2" "$2" "$from" "$to"; done <<'END'
rotate_right(x, 7) ^ rotate_right(x, 18)@rotate_right(x, 18) ^ rotate_right(x, 7)
rotate_right(e, 6) ^ rotate_right(e, 11) ^ rotate_right(e, 25)@rotate_right(e, 25) ^ (rotate_right(e, 6) ^ rotate_right(e, 11))
rotate_right(a, 2) ^ rotate_right(a, 13) ^ rotate_right(a, 22)@rotate_right(a, 13) ^ rotate_right(a, 22) ^ rotate_right(a, 2)
(e & f) ^ ((!e) & g)@g ^ (e & (f ^ g))
(a & b) ^ (a & c) ^ (b & c)@a ^ ((a ^ b) & (a ^ c))
h +% sum1 +% choose@choose +% (sum1 +% h)
sum0 +% majority@majority +% sum0
d +% t1@t1 +% d
t1 +% t2@t2 +% t1
END
}
alternative all other
variant all another '(e & f) ^ ((!e) & g)' '(g & !e) | (f & e)'
variant another another '(a & b) ^ (a & c) ^ (b & c)' '(b & c) | ((b | c) & a)'
variant another another '(word >> bits) |' '(word >> bits) +%'
variant another another 'h +% sum1 +% choose' 'sum1 +% choose +% h'
for name in all other another; do
    both $name
    for form in release checked; do has $name $form "$block" "$words" "$pair" "$prefix"; done
done
twice all sha_prefix 225792
mv "$log/portable.out" "$work/reference"
twice other sha_prefix 225792
cmp -s "$log/portable.out" "$work/reference" || note 'MISMATCH: the other spelling writes other bytes'
number=0
while IFS='@' read -r from to; do
    number=$((number+1))
    variant other other-$number "$from" "$to"
    emit other-$number release
    note "$to"
    has other-$number release "$block" "$words" "$pair" "$prefix"
done <<'END'
g ^ (e & (f ^ g))@f ^ (e & (f ^ g))
a ^ ((a ^ b) & (a ^ c))@a ^ ((a ^ b) | (a ^ c))
32 -% bits@31 -% bits
word <<%@word <<
0x428a2f98@0x428a2f99
sum1 +% h@sum1 +% g
sum1 +% h@sum1 + h
schedule[i - 7]@schedule[i - 6]
rotate_right(a, 22)@rotate_right(a, 21)
rotate_right(e, 11)@rotate_right(f, 11)
rotate_right(e, 6) ^@rotate_right(e, 6) |
let choose = g ^ (e & (f ^ g));@let fg = f ^ g; let choose = g ^ (e & fg); g = fg;
END

note 'Two blocks of bytes'
echo "$bytes" | sha joined block
both joined
has joined release "$octets"
has joined checked mk_sha256_pair_bytes
has one release mk_sha256_pair_bytes
for option in $native $portable; do
    note "$option"
    link joined release sha_bytes -- $option
    runs ./joined.release
done
variant joined joined-renamed compress update
emit joined-renamed release
has joined-renamed release "$octets"
second='compress(&mut b, &y);'
still joined joined-shared "$octets" "$second" 'compress(&mut b, &x);'
still joined joined-same "$octets" "$second" 'compress(&mut a, &y);'
still joined joined-write "$octets" "$second" "b[1] = 2; $second"
still joined joined-constant "$octets" 0x428a2f98 0x428a2f99
still joined joined-rotate "$octets" '32 - bits' '31 - bits'
# One block of bytes and one of words are no pair.
{
    between "$fixtures/sha256_word_pair.mkt" 'pub fn compress_words' 'pub fn together'
    echo "$bytes" | sed 's/y: &\[u8; 64\]/y: \&[u32; 16]/; s/compress(&mut b, &y);/compress_words(\&mut b, \&y);/'
} | sha mixed block
emit mixed release
has mixed release "$pair" "$octets"
