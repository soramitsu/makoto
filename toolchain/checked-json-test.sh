#!/bin/sh
# Build an application against the unchanged local library, then run
# all original contract examples independently of the application.
set -eu
seed=$1
checked=$2
package=$3
library=$4/norito_json
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-checked-json.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
app=$work/client
mkdir -p "$app/src" "$work/norito_json"
cp -R "$library/Kamotsu.toml" "$library/src" "$work/norito_json/"
cat > "$app/Kamotsu.toml" <<'TOML'
[package]
name = "client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
[dependencies]
norito_json = { path = "../norito_json" }
TOML
cat > "$app/src/main.mkt" <<'MKT'
fn main() uses alloc {
    let valid = njson_validate::decide(b"{\"A\":1,\"a\":[true,false,null]}", 1);
    assert valid.ok && !valid.memory;
    let repeated = njson_validate::decide(b"{\"a\":1,\"\\u0061\":2}", 1);
    assert !repeated.ok && !repeated.memory;
    assert njson_validate::validate(b"\"\\ud83d\\ude00\"");
    assert !njson_validate::validate(b"\"\\ud83d\"");
    assert njson_validate::validate_at_depth(b"1", 33);
    assert !njson_validate::validate_at_depth(b"1", 34);
    assert njson_validate::validate(b"1.7976931348623158e308");
    assert !njson_validate::validate(b"1.7976931348623159e308");
    let f = njson_fault::explain(b"[1,]", 1);
    assert f.kind == 2 && f.at == 3;
    let rc = njson_fault::position(b"a\nb", 2);
    assert rc.line == 2 && rc.col == 1;
}
MKT
printf 'makoto-seed/1 sha256:7b2edaca8439d31aa36e92a7f7ab1a5a0024278038a632c54d0f308a9c1cae8c\n' > "$work/library.lock"
"$package" locked "$work/norito_json" "$work/library.lock" > "$work/library.mkt"
[ "$(grep -c '^example ' "$work/library.mkt")" = 119 ]
"$package" lock "$app" > "$work/client.lock"
"$package" locked "$app" "$work/client.lock" > "$work/client.mkt"
for tool in "$seed" "$checked"; do
    "$tool" < "$work/client.mkt" > "$work/client.c"
    cc -std=c11 -O1 -Werror=return-type "$work/client.c" -o "$work/client.bin"
    "$work/client.bin"
done
"$checked" < "$work/library.mkt" > "$work/library.c"
[ "$(grep -c '^m_bool admitted=' "$work/library.c")" = 119 ]
cc -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$work/library.c" -o "$work/examples"
"$work/examples"
echo 'Locked norito_json client passed in both modes and 119 checked examples passed.'
