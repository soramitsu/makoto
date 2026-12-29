#!/bin/sh
# Ukehi exports for verified standalone packages. Pin both the whole
# declaration archive and the ordered replay groups, including examples.
set -eu
if [ "$#" != 1 ]; then
    echo "usage: $0 BIN" >&2
    exit 2
fi
derive=$1/makoto-derive
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-type-headers.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

check_archive() {
    "$derive" "$1" "$work/source" > "$work/archive"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/archive")
    else
        hash=$(shasum -a 256 < "$work/archive")
    fi
    test "${hash%% *}" = "$2"
}

check_full() {
    check_archive inventory-full "$1"
    "$derive" replay-stream "$work/source" > "$work/stream"
    echo "makoto-stream-replay/1 $2 sha256:$3" | cmp - "$work/stream"
}

package_with() {
    {
        printf '%s\n' "$1"
        if [ "$#" -gt 1 ]; then printf '\n'; fi
        cat <<'MKT'
fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}
MKT
    } > "$work/source"
}

# The ordinary inventory command keeps its historical profile.
package_with 'struct Width { value: u128, }' gap
check_full edcd505bab94badaa028f322ef0356d96d7d67f2fbd2cba34c8eae4dd4603cd7 \
    2 dbdd5613c2b6539b3b56bf55020a191d32900bf6fa39a91f7f63b2585eaa4fe2
check_archive inventory 6c4442c7313b44aa4735a825c363dc54826016908aedf7e0dbe03385c85baa51

package_with '#[linear]
struct Ticket { number: u64, }' gap
check_full abfcae629b809a4292efa322af2c540ae668086ed740cb8b75acc3edca5b679d \
    2 0d3252712ab0ba2ffde49e5d1f99c291709acb372b8db57225f4f7e356efd05c

package_with 'enum Value { Empty, SomeValue(u64) }' gap
check_full f6c46836016157eb708355c47c42a567e6a7f96a496d8e0ae2102773adda70ca \
    2 8add9160d7fe2da7e4cbf82951fc685e82c787dfe6b4e4d7c0ce093a06803a39

package_with 'struct Wrapper(u64);' gap
check_full 8291b3631bc2069374b46498ab1d639bc949a61a0903b2b0d31c48d91d764270 \
    2 307f3db247c857760a44e92b4498a71bf4f52b60aeef0562f7ce671cd7324474

package_with '#[derive(Copy)]
struct Plain { x: u64, }

enum State { Empty, Full }' gap
check_full b9ae2a33bc604aff0f8d031885ec18e4448bb928c0b3a8e96a95733f45b2730b \
    2 11d42daf21ab7c200949ab09f0762e0fcb1b2aa84de0cdf745f4b0e2e1912cef

package_with '#[derive(Copy)]
struct Word { n: u32, }'
check_full c91ae4fd1b7685cbf03d25666a573081bc635fd92df464f59c36b95310404e04 \
    2 e601f79f8757f7f25103d89590782b6c53f6785ed8dc708086967e7b16dfc339

# The declaration belongs to its module, including tagged specifications.
cat > "$work/source" <<'MKT'
mod checks;
fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}

#file checks
pub fn is_valid(x: u64) -> bool {
    return x == 0;
}

#spec checks
#[linear]
pub struct Ticket { id: u64, }
pub fn is_valid(x: u64) -> bool
    ensures result == (x == 0);
example is_valid(0) admits true;
example is_valid(1) forbids true;
MKT
check_full e41e17360c75128b242dac6525b01be1a86e4bcf8778ca16bc89b3fbe81a343f \
    7 898b3f0fa8f76e731a0ce1786e5bf925bec9efd17337a6f753d7cc5f9423d193

package_with 'struct Envelope { value: Result<u64, u8>, }'
check_full 063f39da683d52f7bc0df0134a8318dcc50d19956ed73590b2407785f4a568fd \
    2 cb6c66c126f48c971cd0e2090bfd9fdc050d223215b2a0683e9000964405802a

package_with 'struct Envelope { value: (u64, u8), }'
check_full e9cdf230e578c55ee6796c99c08374a8d55acdb7a88e81f16cbb42c95a4e3835 \
    2 9a604a2025f950f185fa3b1a35ae0ab93b0e208cd657a66de4cc6a02a077c840

package_with 'struct Envelope { value: Option<(u64, u8)>, }'
check_full d30073939486fd4f22865c68371aa979dd738c028f0151a73ec39fa2132b3108 \
    2 99cc3d431a5952a8a32de526c11925f5c2bcee4553344d34a7ea332e32a4f857

package_with 'struct Envelope { value: Box<u64>, }'
check_full 9c63862d0b1acc958b1e9d50606d471f8c6b6f99e8c95182a58c06d64f3fad4b \
    2 5641cf8a78ab81fdbed72b12c8a10fa389006a4b7b53e9563455bf9c173d83f0

package_with 'const EMPTY: Option<(u64, u8)> = None;'
check_full ab680a7d5d26d8609e89f624284e821f31f3011b359148a7d8ec48d113d11160 \
    2 f1488c6b573e01a395b6a764f172ceee0557e74b112c28b04b141e6a7d94b129

package_with 'struct Envelope { value: u8, } invariant |v| v.value <= 5'
check_full a119926381e355794edbbbd27a1d9b95a5caa20cb3403f5ac6a6d678759e23f4 \
    2 2f2fc046295e5dfa8eb3cc0bfe34cbc027567e489dcb0adb8d18a35e4a88d1dd

package_with 'struct Rates { hi: i128, lo: i16, signed: i8, use_it: bool, }'
check_full c303747a1de661d85554f2e26be1400fcaf5823c0a15fe93b4b669e8d84b5d25 \
    2 493b57345155b049a7e4da1dcef2ff0a1433314d79ca78c2b347af1e7c971ccb

package_with 'enum Thing { Pair(u8, bool), Empty, Triple(i32, u16, u64), }'
check_full 5838fc6944a624a83aea04efa803dfdf3bbc685e2b26c7fe7752d4333cb81f76 \
    2 b486f30378c377f6f42e8228b41d56bbecd673c4a8f517c4d3fa355b2ae5cdcf

package_with 'struct Pair(u8, bool);
struct Frame { enabled: bool, pair: (i32, bool), v: Option<u64>, }'
check_full 12b09b3980972c3070fa498f47a11a83ebd3f2094e5dc852921963157d58f868 \
    2 ea3ed9c44e1fad95a7ee3ad5a792e608b5fd4fefc5ce7092e9d60438d71620e8

# Repeated anonymous carriers contribute exactly one definition.
package_with 'struct Group { choice: Result<bool, u32>, flags: (u8, bool), }
struct Other { extra: (u8, bool), }'
check_full 52f352055f5ee1e138d25b154da40d5d325b81419b2a967c21290bf6c2239947 \
    2 89b69870ef8759bf9688c57af0db1dd7d6ead73769e67882785bdb4309651924

# Dependencies can defer an early record beyond independent declarations.
package_with 'struct Envelope { payload: (i16, bool), }
struct Plain { flag: bool, }
enum Tag { First, Last }'
check_full 90254b73dec800accdfa0aa512420aaa6c21b74c32b0de3562dd1b33b294d945 \
    2 62b839706eb86fb98fb19bf862a6010a258a4c87bf2048b616b46b3925e2033d

package_with 'enum Code { Id(u32) }'
check_full 866e4dfe38a3e04b7667ab0082b0201e05c84c5d8e4e27a78b12149f87db9e02 \
    2 c2de3c73707780918c4ca7212781bc0d2bffe055b1ddd39dd1fc454a116581d3

package_with 'struct Tiny { inner: u8, } invariant |v| v.inner <= 5
struct Outer { item: Tiny, }'
check_full e3d74a4dca99be2f6461bd81b9273b3e56080b32f13c6584c37bd42c02717ec4 \
    2 6013fd01233549689bb40b9c71855db6f5d3df9207ce73651736bf6424ba878c

package_with 'struct Tiny(u8, u64);
struct Outer { item: Tiny, }'
check_full 451fa5a72b2ff2575cd0ef82bba1e0d7ad3a603e700a52dba51dbfae86bd9663 \
    2 3e7827dbb5a963662be31e6666bc0de67fd4802eb24eae4bf69bd8ae7ec6544e

package_with 'struct Payload { value: u128, }
struct Outer { item: Payload, }'
check_full 12e684713203d92576a7c2d7fb64385e5abbf617ac48846ca1f211fe176b43bf \
    2 089a7804cd006650258546fd2e569980e5ce7b8eeec14cd138d40cbc0d17cdda

package_with 'struct Item { n: i32, }
struct Outer { item: Item, }'
check_full 539ebd897fb282fd551d88be7c5c583797aeed14826afc7dc2f794f7e0ac3996 \
    2 8e728c7422943fae3ff36b2bf35ac61eb9aff067eac0ac607a211baa1aad45bc

package_with 'struct Final { next: (u64, u8,), }'
check_full 63abf8679e2da12db5726d7946e17822270845e36406c803719317bc6d992ef5 \
    2 5bc3f009b8e3980f548c1bd36e315c85e099a89379a0f6a95f9ebbe70891d38a

package_with 'struct Pair { left: Box<u32>, right: Shared<bool>, }'
check_full c510c250dc0372a49f01ebbbf4631e785f9f94c4eba7d861d187b22b0929dc3c \
    2 5f4d8f543264fdd2370f1b33c6871cb62fa93c64ba4b7cd2d4c185686c5eaa74

# Refuse unresolved, cyclic, duplicate and malformed declarations in
# both modes. No partial archive or replay receipt can escape.
for declaration in \
    'struct Rec { next: Rec, }' \
    'struct One { n: u64, } struct One { m: bool, }' \
    'struct Bad { value: Result<Unknown, u8>, }' \
    'enum Bad { Empty, Value(u64,,bool) }' \
    'struct Typo { value: (u8,), }' \
    'struct Same { n: u64, n: u8, }' \
    'enum Repeated { First, First }'
do
    package_with "$declaration"
    for mode in inventory-full replay-stream; do
        rc=0
        "$derive" "$mode" "$work/source" > "$work/bad" 2> "$work/error" || rc=$?
        test "$rc" = 1
        test ! -s "$work/bad"
    done
done

echo "Verified 25 type headers, 55 obligations, the historical inventory and 7 rejection cases"
