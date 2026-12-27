#!/bin/sh
# Keep all eight original modules and companions byte for byte. Replace
# only the empty executable that the resolver supplies for a library.
set -eu
package=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-serde-json.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'serde_json regression failed (%s)\n' "$1" >&2; exit 1; }
"$package" lock "$catalog/serde_json" > "$tmp/lock"
"$package" locked "$catalog/serde_json" "$tmp/lock" > "$tmp/library"
[ "$(grep -c '^example ' "$tmp/library")" -eq 256 ] || fail 'original example inventory'
[ "$(grep -c '^fn main() {}$' "$tmp/library")" -eq 1 ] || fail 'missing harness'
cat > "$tmp/main" <<'MKT'
fn bytes(data:&[u8], expected:&[u8]) -> bool {
    if data.len() != expected.len() { return false; }
    for i in 0..data.len() {
        if data[i] != expected[i] { return false; }
    }
    true
}
fn canonical(data:&[u8]) -> bool {
    let checked = json_canon::check(&data,0,64);
    let span = match checked {
        Ok(value) => value,
        Err(_) => { return false; }
    };
    let count = json_read::count(&data,span);
    count == Ok(2)
}
fn duplicate(data:&[u8]) -> bool {
    let mut scratch = [0usize;8];
    let measured = json_canon::canonical_len(&data,0,64,&mut scratch);
    let problem:bool = match measured {
        Ok(_) => { return false; },
        Err(value) => value.kind == json_scan::ERR_DUPLICATE,
    };
    problem
}
fn main() uses alloc {
    let mut dst:Vec<u8> = vec_new();
    let report = json_canon::canonical_vec(b" { \"b\": 1, \"a\": [1E5] }",0,64,&mut dst);
    assert report == Ok(18);
    assert bytes(&dst,b"{\"a\":[1e+5],\"b\":1}");
    assert canonical(&dst);
    assert !canonical(b"{\"z\":1,\"a\":2}");
    assert duplicate(b"{\"a\":1,\"\\u0061\":2}");

    let mut w = json_write::new(false);
    let mut buf = [0u8;64];
    let start = json_write::begin_array(&mut w,&mut buf);
    let item = json_write::signed(&mut w,&mut buf,-42);
    let done = json_write::end_array(&mut w,&mut buf);
    assert start && item && done && w.len == 5;
    assert bytes(&buf[0..5],b"[-42]");
    let extra = json_write::null(&mut w,&mut buf);
    assert !extra && w.len == 5 && w.error.kind != 0;

    let mut pos=0usize;
    let parsed = json_serde::i128_value(b" -42,", &mut pos);
    assert pos == 4 && parsed == Ok(-42);
    let finish = json_serde::value_end(b" [1] ",0,127);
    assert finish == Ok(4);
    let bits = json_float::from_parts(true,15,-1);
    assert bits == 4609434218613702656;
    let printed = json_debug::debug_str(b"a\"b",0,3,&mut buf,0);
    assert printed == 6 && bytes(&buf[0..6],b"\"a\\\"b\"");
    let count = json_message::custom_message(b"oops",b"{\n}",2,&mut buf,0);
    assert count == 23 && bytes(&buf[0..23],b"oops at line 2 column 0");
}

MKT
sed '/^fn main() {}$/,$d' "$tmp/library" > "$tmp/source"
cat "$tmp/main" >> "$tmp/source"
sed '1,/^fn main() {}$/d' "$tmp/library" >> "$tmp/source"
"$checked" < "$tmp/source" > "$tmp/test.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 256 ] || fail 'generated examples'
cc -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/examples"
"$tmp/examples"
cc -std=c11 -O1 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
"$tmp/test"
echo 'serde_json passed 256 examples, key sorting, duplicate refusal, reader, writer, typed integer, float, escaping and diagnostic text.'
