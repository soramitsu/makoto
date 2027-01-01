#!/bin/sh
# Keep all three package files intact. Only the library's generated
# empty harness is replaced with calls to its public API.
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-base32.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Base32 regression failed (%s)\n' "$1" >&2; exit 1; }
"$package" lock "$catalog/data_encoding" > "$tmp/lock"
"$package" locked "$catalog/data_encoding" "$tmp/lock" > "$tmp/library"
[ "$(grep -c '^fn main() {}$' "$tmp/library")" -eq 1 ] || fail 'library harness'
sed '/^fn main() {}$/,$d' "$tmp/library" > "$tmp/source"
cat >> "$tmp/source" <<'MKT'
use base32::DecodeError;

fn same(data:&[u8], expected:&[u8]) -> bool {
    if data.len() != expected.len() { return false; }
    for i in 0..data.len() {
        if data[i] != expected[i] { return false; }
    }
    true
}

fn main() {
    let mut text=[0u8;16];
    let write=base32::encode(b"foobar",true,&mut text);
    assert write && same(&text,b"MZXW6YTBOI======");
    let mut dst=[0u8;10];
    let read=base32::decode_pad(&text,&mut dst);
    assert read == Ok(6) && same(&dst[0..6],b"foobar");
    let mut small=[255u8;2];
    let refused=base32::encode(b"foo",false,&mut small);
    assert !refused && small[0]==255 && small[1]==255;
    let mut block=[0u8;5];
    let bad=base32::decode_pad(b"M======M",&mut block);
    assert bad==Err(DecodeError::Symbol(1));
    let padding=base32::decode_pad(b"MYY=====",&mut block);
    assert padding==Err(DecodeError::Padding(3));
    let mut single=[0u8;1];
    let size=base32::decode_nopad(b"M",&mut single);
    assert size==Err(DecodeError::Length(0));
    let trailing=base32::decode_nopad(b"MZ",&mut single);
    assert trailing==Err(DecodeError::Trailing(1));
    let lower=base32::decode_nopad(b"mY",&mut single);
    assert lower==Err(DecodeError::Symbol(0));
    let short=base32::decode_nopad(b"MY",&mut small);
    assert short==Err(DecodeError::OutputLength);
    for j in 0..256usize {
        single[0]=j as u8;
        let encoded=base32::encode(&single,false,&mut small);
        assert encoded;
        single[0]=0;
        let decoded=base32::decode_nopad(&small,&mut single);
        assert decoded == Ok(1) && single[0]==j as u8;
    }
}
MKT
sed '1,/^fn main() {}$/d' "$tmp/library" >> "$tmp/source"
for tool in "$compiler" "$checked"; do
    "$tool" < "$tmp/source" > "$tmp/test.c" || fail "$tool"
    cc -std=c11 -Werror=return-type -O1 "$tmp/test.c" -o "$tmp/test"
    "$tmp/test" || fail "$tool"
done
echo 'Base32 passed the padded RFC 4648 vector, all 256 one-byte round trips and five distinct errors in both modes.'
