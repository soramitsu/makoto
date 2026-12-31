#!/bin/sh
# Keep all five original modules and companions byte for byte. Replace
# only the empty executable that the resolver supplies for a library.
set -eu
package=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-h2.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'HTTP/2 regression failed (%s)\n' "$1" >&2; exit 1; }
"$package" lock "$catalog/h2" > "$tmp/lock"
"$package" locked "$catalog/h2" "$tmp/lock" > "$tmp/library"
[ "$(grep -c '^example ' "$tmp/library")" -eq 95 ] || fail 'original example inventory'
[ "$(grep -c '^fn main() {}$' "$tmp/library")" -eq 1 ] || fail 'missing harness'
cat > "$tmp/main" <<'MKT'
fn main() {
    let mut data = [0u8; 72];
    let width = hpack::encode_int(&mut data, 0, 1337, 5, 0);
    assert width == 3 && data[0] == 31 && data[1] == 154 && data[2] == 10;
    let decoded = hpack::decode_int(&data, 0, width, 5);
    assert decoded.ok && decoded.next == width && decoded.value == 1337;
    let truncated = hpack::decode_int(&data, 0, 2, 5);
    assert !truncated.ok;

    let mut c = conn::client(65535, 65535, 16384);
    let payload = [1u8,2,3,4,5,6,7,8];
    let first = conn::ping(&mut c, payload);
    let repeated = conn::ping(&mut c, payload);
    assert first && !repeated;
    let short = conn::flush(&mut c, &mut data[0..50], 0);
    assert short == 0;
    let count = conn::flush(&mut c, &mut data, 1);
    assert count == 68;
    let preface = h2_frame::PREFACE;
    for i in 0..24usize { assert data[1+i] == preface[i]; }
    assert data[27] == 18 && data[28] == h2_frame::SETTINGS;
    assert data[54] == 8 && data[55] == h2_frame::PING;
    for j in 0..8usize { assert data[61+j] == payload[j]; }
    let exhausted = conn::flush(&mut c, &mut data, 0);
    assert exhausted == 0;
    conn::goaway(&mut c, h2_frame::PROTOCOL_ERROR);
    assert conn::is_closed(&c);
}
MKT
sed '/^fn main() {}$/,$d' "$tmp/library" > "$tmp/source"
cat "$tmp/main" >> "$tmp/source"
sed '1,/^fn main() {}$/d' "$tmp/library" >> "$tmp/source"
"$checked" < "$tmp/source" > "$tmp/test.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 95 ] || fail 'generated examples'
cc -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/examples"
"$tmp/examples"
cc -std=c11 -O1 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
"$tmp/test"
echo 'HTTP/2 passed all 95 examples, HPACK integer and truncation checks, preface, SETTINGS, PING and GOAWAY.'
