#!/bin/sh
# Both path and bytes supply a private concat_length lemma. The client
# uses each module's own implementation, including the original proofs.
set -eu
driver=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-owned.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "files_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
fs = true
alloc = true
EOF
cat > "$tmp/src/main.mkt" <<'EOF'
use std::path::join;
use std::fs::read;
use std::fs::write_new;
use std::json_text::compact;
use std::bytes::equal;
fn exercise() -> Result<(), i64> uses fs, alloc {
    let location: Vec<u8> = join(b".", b"sample")?;
    assert equal(&location, b"./sample");
    let created = write_new(&location, b" [ 2 ] ");
    match created { Ok(_) => {}, Err(e) => { return Err(e); } }
    let duplicate = write_new(&location, b"lost");
    match duplicate { Ok(_) => { assert false; }, Err(e) => { assert e < 0; } }
    let data: Vec<u8> = read(&location, 7)?;
    assert equal(&data, b" [ 2 ] ");
    let short = read(&location, 6);
    match short { Ok(_) => { assert false; }, Err(code) => { assert code == -27; } }
    let value = compact(&data);
    match value { Some(bytes) => { assert equal(&bytes, b"[2]"); }, None => { assert false; } }
    let invalid = compact(b"[1,]");
    match invalid { Some(_) => { assert false; }, None => {} }
    let again = read(&location, 7);
    match again { Ok(content) => { assert equal(&content, b" [ 2 ] "); }, Err(_) => { assert false; } }
    Ok(())
}
fn main() uses fs, alloc {
    let ok = exercise();
    match ok { Ok(_) => {}, Err(_) => { assert false; } }
}
EOF
"$driver" freeze "$tmp" "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
"$driver" build-locked "$tmp" "$tmp/pin" > "$tmp/normal.c"
"$checked" < "$tmp/input" > "$tmp/checked.c"
# path (51), fs (10), json_text (30) and their shared bytes dependency (59).
examples=$(grep -c '^m_bool admitted=1;' "$tmp/checked.c" || :)
if [ "$examples" != 150 ]; then
    echo "File and path imports emitted $examples of 150 expected examples." >&2
    exit 1
fi
for mode in normal checked; do
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/$mode.c" -o "$tmp/program"
    mkdir "$tmp/$mode"
    (cd "$tmp/$mode" && "$tmp/program")
    printf ' [ 2 ] ' | cmp - "$tmp/$mode/sample"
done
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/checked.c" -o "$tmp/test"
(cd "$tmp" && ./test)
reject() {
    sed "$1" "$tmp/input" > "$tmp/invalid"
    if cmp -s "$tmp/input" "$tmp/invalid"; then exit 1; fi
    code=0
    "$checked" < "$tmp/invalid" > "$tmp/invalid.c" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ]; then echo "unexpected status $code for $1" >&2; exit 1; fi
}
reject 's/match value {/let copy = value; match value {/'
reject 's/match again {/let copy = again; match again {/'
reject 's/Some(bytes) => {/Some(bytes) => { let copy: Vec<u8> = bytes;/'
reject 's/Ok(content) => {/Ok(content) => { vec_clear(\&mut content);/'
reject 's/let value = compact(\&data);/let value: Option<Vec<u8>> = Some(data);/'
reject 's/let again = read(\&location, 7);/let again: Result<Vec<u8>, i64> = Ok(data);/'
reject 's/uses fs, alloc {/uses alloc {/'
echo "File and path results, JSON compaction, $examples examples and seven ownership and effect refusals passed."
