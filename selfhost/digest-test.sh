#!/bin/sh
# Exercise the Makoto implementation with the seed, independently of Kamotsu.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(dirname "$0")
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-digest.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

cp "$here/tools/digest.mkt" "$here/tools/digest.spec.mkt" "$tmp/"
# Keep raw word checks beside the module-private SHA-256 helpers.
cat >> "$tmp/digest.mkt" <<'MKT'

pub fn known_answers() uses alloc {
    // "abc" in word order. Check that a previous digest is overwritten.
    let mut words: [u64; 8] = [0; 8];
    sha256(b"", &mut words);
    sha256(b"abc", &mut words);
    let abc = [0xba7816bfu64, 0x8f01cfea, 0x414140de, 0x5dae2223,
               0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad];
    assert words == abc;
    assert digest_digit(&words, 0) == 98 && digest_digit(&words, 63) == 100;
    assert digest_digit(&words, 64) == 0;

    let empty: bool = digest_matches(b"", b"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert empty;
    let short: bool = digest_matches(b"abc", b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert short;
    let padded: bool = digest_matches(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                          b"248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
    assert padded;
    // Changed data, last digit, case, wrong length and trailing newline.
    let wrong_data: bool = digest_matches(b"abd", b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert !wrong_data;
    let wrong_digit: bool = digest_matches(b"abc", b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ae");
    assert !wrong_digit;
    let uppercase: bool = digest_matches(b"abc", b"Ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert !uppercase;
    let missing_digit: bool = digest_matches(b"abc", b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015a");
    assert !missing_digit;
    let trailing_newline: bool = digest_matches(b"abc", b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\n");
    assert !trailing_newline;
    let mut dst: Vec<u8> = vec_new();
    let first: bool = digest_append(b"", &mut dst);
    let second: bool = digest_append(b"abc", &mut dst);
    assert first && second && dst.len() == 128;
    let prefix: bool = digest_matches(b"", &dst[0..64]);
    let suffix: bool = digest_matches(b"abc", &dst[64..128]);
    assert prefix && suffix;
}
MKT
cat > "$tmp/main.mkt" <<'MKT'
mod digest;
use digest::known_answers;
use digest::print_digest;

fn main() -> u8 uses io, alloc {
    known_answers();
    let mut input: Vec<u8> = vec_new();
    let mut left: usize = 16777217;
    while left > 0
        decreases left
    {
        left -= 1;
        match read_byte() {
            Some(byte) => {
                let ok: bool = vec_try_reserve(&mut input, 1);
                if !ok { return 2; }
                vec_push(&mut input, byte);
            }
            None => {
                print_digest(&input);
                return 0;
            }
        }
    }
    return 1;
}
MKT
sh "$here/input.sh" "$tmp" digest > "$tmp/input.mkt"
"$compiler" < "$tmp/input.mkt" > "$tmp/digest.c"
"${CC:-cc}" -std=c11 -O2 "$tmp/digest.c" -o "$tmp/run"

# Compare exact bytes, so a newline or extra diagnostic also fails.
check_input() {
    if command -v sha256sum >/dev/null 2>&1; then
        reference=$(sha256sum < "$tmp/data")
    else
        reference=$(shasum -a 256 < "$tmp/data")
    fi
    printf '%s' "${reference%% *}" > "$tmp/expected"
    "$tmp/run" < "$tmp/data" > "$tmp/observed"
    cmp "$tmp/expected" "$tmp/observed" || {
        printf 'SHA-256 mismatch for %s\n' "$1" >&2
        exit 1
    }
}

# Non-text data and both sides of the one- and two-block padding boundaries.
awk 'BEGIN { for (i = 0; i < 256; ++i) printf "%c", i }' > "$tmp/all-bytes"
: > "$tmp/data"
check_input 'empty input'
for size in 1 55 56 57 63 64 65 119 120 121 127 128 129 255 256; do
    head -c "$size" "$tmp/all-bytes" > "$tmp/data"
    check_input "$size binary bytes"
done

# The million-'a' standard vector and a multi-megabyte source input.
head -c 1000000 /dev/zero | tr '\000' a > "$tmp/data"
check_input 'one million a characters'
printf '%s' cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0 > "$tmp/known"
cmp "$tmp/known" "$tmp/observed"
awk '{ src = src $0 "\n" } END { for (i = 0; i < 512; ++i) printf "%s", src }' \
    "$tmp/digest.mkt" > "$tmp/data"
check_input 'repeated Makoto source'
echo 'SHA-256 vectors, hex checks and 18 system digest comparisons passed'
