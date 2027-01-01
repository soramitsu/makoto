#!/bin/sh
# Build an application against the unchanged local library, then run
# all original contract examples independently of the application.
set -eu
seed=$1
checked=$2
package=$3
library=$4/toml_v1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-checked-toml.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
app=$work/client
mkdir -p "$app/src" "$work/toml_v1"
cp -R "$library/Kamotsu.toml" "$library/src" "$work/toml_v1/"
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
toml_v1 = { path = "../toml_v1" }
TOML
cat > "$app/src/main.mkt" <<'MKT'
use tomlv1_tree::Node;
fn main() uses alloc {
    let text = b"[site]\nname = \"abc\"\ncount = -42\nlive = true\n";
    let mut data: Vec<Node> = vec_new();
    let valid = tomlv1_doc::parse_vec(&text, tomlv1_scan::RULES_08, &mut data);
    assert valid.status == tomlv1_scan::STATUS_OK && valid.used == 5;
    let key = tomlv1_read::find(&text, &data, b"site.name");
    assert tomlv1_read::string_is(&text, &data, key, b"abc");
    let count = tomlv1_read::find(&text, &data, b"site.count");
    assert tomlv1_read::integer(&text, &data, count) == Some(-42);
    let flag = tomlv1_read::find(&text, &data, b"site.live");
    assert tomlv1_read::boolean(&text, &data, flag) == Some(true);
    let missing = tomlv1_read::find(&text, &data, b"site.other");
    assert missing == tomlv1_read::ABSENT;
    let mut failed: Vec<Node> = vec_new();
    let duplicate = tomlv1_doc::parse_vec(b"x=1\nx=2", tomlv1_scan::RULES_08, &mut failed);
    assert duplicate.status == tomlv1_scan::STATUS_REFUSED;
    let mut empty: Vec<Node> = vec_new();
    let short = tomlv1_doc::parse(b"x=1", tomlv1_scan::RULES_08, &mut empty);
    assert short.status == tomlv1_scan::STATUS_ROOM;
}
MKT
printf 'makoto-seed/1 sha256:80098f6fa8e8806b4407c91c7fe782158030514c6847ebfc39c139d9e65f7a06\n' > "$work/library.lock"
"$package" locked "$work/toml_v1" "$work/library.lock" > "$work/library.mkt"
[ "$(grep -c '^example ' "$work/library.mkt")" = 183 ]
"$package" lock "$app" > "$work/client.lock"
"$package" locked "$app" "$work/client.lock" > "$work/client.mkt"
for tool in "$seed" "$checked"; do
    "$tool" < "$work/client.mkt" > "$work/client.c"
    cc -std=c11 -O1 -Werror=return-type "$work/client.c" -o "$work/client.bin"
    "$work/client.bin"
done
"$checked" < "$work/library.mkt" > "$work/library.c"
[ "$(grep -c '^m_bool admitted=' "$work/library.c")" = 183 ]
cc -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$work/library.c" -o "$work/examples"
"$work/examples"
echo 'Locked toml_v1 client passed in both modes and 183 checked examples passed.'
