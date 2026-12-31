#!/bin/sh
# Check local reads of all three captures returned by the real pattern matcher.
set -eu
driver=$1
seed=$2
checked=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/capture-reader.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'TOML'
[package]
name = "capture_reader"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
TOML
cat > "$tmp/src/main.mkt" <<'MKT'
use std::bytes::find;
fn line(raw: &[u8], want: u64) -> Option<bool> uses alloc {
    let hit = std::byte_pattern::search(&raw,b"BarrierEdits.lean:@d@:@d@: error: @l@",0)?;
    if hit.start != 0 || hit.end != raw.len() || hit.captures.len() != 3 { return None; }
    let row = std::decimal::parse_u64(&hit.captures[0])?;
    let column = std::decimal::parse_u64(&hit.captures[1])?;
    if row != want || column != 60 { return Some(false); }
    if find(&hit.captures[2],b"failed",0) == hit.captures[2].len() ||
       find(&hit.captures[2],b"rfl",0) == hit.captures[2].len() { return Some(false); }
    Some(true)
}
fn main() uses alloc {
    let good = b"BarrierEdits.lean:17:60: error: Tactic rfl failed";
    assert line(&good,17) == Some(true);
    assert line(&good,16) == Some(false);
    assert line(b"BarrierEdits.lean:17:61: error: Tactic rfl failed",17) == Some(false);
    assert line(b"BarrierEdits.lean:17:60: error: Tactic sorry failed",17) == Some(false);
    assert line(b"BarrierEdits.lean:17:60: error: Tactic rfl",17) == Some(false);
    assert line(b"BarrierEdits.lean:18446744073709551616:60: error: Tactic rfl failed",17) == None;
    assert line(b"",0) == None;
}
MKT
"$driver" lock "$tmp" > "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
"$driver" source "$tmp" | cmp "$tmp/input" -
for mode in seed checked; do
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    if [ "$mode" = checked ]; then
        "$checked" < "$tmp/input" > "$tmp/program.c"
        n=$(grep -c '^example ' "$tmp/input")
        test "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = "$n"
        echo "All $n linked examples emitted."
        set -- "$@" -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    else
        "$seed" < "$tmp/input" > "$tmp/program.c"
    fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/program"
    "$tmp/program"
    echo "Capture reader passed in $mode mode."
done

