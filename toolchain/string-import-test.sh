#!/bin/sh
set -eu
driver=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-string.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "text_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
EOF
cat > "$tmp/src/main.mkt" <<'EOF'
use std::string::String;
fn check_text() -> Result<(), AllocError> uses alloc {
    let mut text: String = String::try_from("m")?;
    let step: Result<(), AllocError> = text.try_push_str("誠");
    match step { Ok(_) => {}, Err(_) => { return Err(AllocError {}); } }
    assert text.byte_len() == 4;
    assert text.byte_at(0) == 109;
    assert text.byte_at(1) == 232;
    Ok(())
}
fn main() uses alloc {
    let result1 = check_text();
    match result1 { Ok(_) => {}, Err(_) => { assert false; } }
}
EOF
"$driver" freeze "$tmp" "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
"$driver" build-locked "$tmp" "$tmp/pin" > "$tmp/normal.c"
"$checked" < "$tmp/input" > "$tmp/checked.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" = 12 ]
for mode in normal checked; do
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/$mode.c" -o "$tmp/program"
    "$tmp/program"
done
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/checked.c" -o "$tmp/test"
"$tmp/test"
for edit in 's/pub fn try_from(/fn try_from(/' 's/let mut text/let text/' 's/String::try_from/Absent::try_from/' 's/use __std_string::String;//'; do
    sed "$edit" "$tmp/input" > "$tmp/invalid"
    if cmp -s "$tmp/input" "$tmp/invalid"; then exit 1; fi
    code=0
    "$checked" < "$tmp/invalid" > "$tmp/bad.c" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ]; then echo "unexpected status $code for $edit" >&2; exit 1; fi
done
echo 'Imported String construction, UTF-8 append, borrowed methods, 12 examples and four refusals passed.'
