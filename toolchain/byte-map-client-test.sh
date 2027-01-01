#!/bin/sh
# Resolve the standard byte dictionary, exercise both compilers and
# check the contents of a duplicate after the original was mutated.
set -eu
test "$#" = 3
ulimit -c 0
driver=$1
regular=$2
checked=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-map.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat >"$tmp/Kamotsu.toml" <<'TOML'
[package]
name = "byte_map_client"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"

[capabilities]
alloc = true
TOML
cat >"$tmp/src/main.mkt" <<'MKT'
use std::byte_map::Map;
use std::byte_map::empty;
use std::byte_map::size;
use std::byte_map::contains;
use std::byte_map::insert;
use std::byte_map::remove;
use std::byte_map::get;
use std::byte_map::duplicate;
use std::byte_map::key_at;

fn verify(map: &Map) -> Option<()> uses alloc {
    let first = key_at(&map,0)?;
    let next = key_at(&map,1)?;
    let last = key_at(&map,2)?;
    let value = get(&map,b"a")?;
    if first.len() != 0 || next.len() != 1 || next[0] != 97 || last.len() != 1 || last[0] != 98 { return None; }
    if value.len() != 1 || value[0] != 88 { return None; }
    Some(())
}
fn exercise() -> Option<()> uses alloc {
    let mut map = empty();
    if size(&map) != 0 { return None; }
    insert(&mut map,b"b",b"B")?;
    insert(&mut map,b"a",b"A")?;
    insert(&mut map,b"",b"")?;
    insert(&mut map,b"a",b"X")?;
    if size(&map) != 3 || !contains(&map,b"") || !contains(&map,b"a") { return None; }
    verify(&map)?;
    let other = duplicate(&map)?;
    if !remove(&mut map,b"a") || remove(&mut map,b"a") || size(&map) != 2 { return None; }
    if contains(&map,b"a") || !contains(&map,b"b") { return None; }
    verify(&other)?;
    Some(())
}
fn main() -> u8 uses alloc {
    if exercise() == None { return 1; }
    0
}
MKT
fail() { echo "Byte map failed ($1)" >&2; exit 1; }
"$driver" lock "$tmp" > "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
"$driver" source "$tmp" | cmp - "$tmp/input"
for name in byte_map byte_index bytes; do
    test "$(grep -cx "#file __std_$name" "$tmp/input")" = 1
done
test "$(grep -c '^example ' "$tmp/input")" = 128
compile() {
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types "$@"
    if test "${SANITIZE:-0}" = 1; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/app"
}
examples() {
    test "$(grep -c '^m_bool admitted=1;' "$tmp/code.c")" = 128
    compile -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
}
for mode in build-locked build-checked-locked; do
    tool=$regular
    if test "$mode" = build-checked-locked; then tool=$checked; fi
    "$driver" "$mode" "$tmp" "$tmp/pin" >"$tmp/code.c"
    "$tool" <"$tmp/input" | cmp - "$tmp/code.c"
    compile
    "$tmp/app"
done
examples
"$tmp/app"
edit() {
    sed "$1" "$tmp/input" >"$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then fail "edit missing $1"; fi
}
reject() {
    edit "$1"
    rc=0
    "$tool" <"$tmp/bad" >"$tmp/code.c" 2>"$tmp/error" || rc=$?
    test "$rc" = 1 || fail "accepted $1"
    grep -q 'unsupported or invalid' "$tmp/error" || fail "diagnostic $1"
}
# Inject an allowed copy failure, once before any donor exists, once
# after the key is owned, and once while replacing a live value.
awk '
    /^pub fn copy\(data: .*\{$/ {
        print
        print "    if data.len() == 3 { return None; }"
        next
    }
    /^    verify\(&map\)\?;/ {
        print "    if insert(&mut map,b\"bad\",b\"C\") != None { return None; }"
        print "    if insert(&mut map,b\"c\",b\"bad\") != None { return None; }"
        print "    if insert(&mut map,b\"a\",b\"bad\") != None { return None; }"
        print "    if size(&map) != 3 || contains(&map,b\"c\") { return None; }"
    }
    { print }
' "$tmp/input" >"$tmp/failure"
test "$(grep -c 'if insert(&mut map,' "$tmp/failure")" = 3
grep -Fq 'if data.len() == 3 { return None; }' "$tmp/failure"
for tool in "$regular" "$checked"; do
    "$tool" <"$tmp/failure" >"$tmp/code.c"
    compile
    "$tmp/app"
    reject 's/rows:vec_new()/rows:vec_new(1)/'
    reject 's/map.rows\[mid\].key/map.rows[mid].missing/'
    reject 's/map.rows\[slot\].value = copy/map.rows[slot].missing = copy/'
    reject 's/map.rows\[slot\].value = copy(\&value)?/map.rows[slot].value = copy(\&value)/'
    reject 's/let row = Binding { key:copy(\&key)?,value:copy(\&value)? }/let row = Binding { key:copy(\&key)?,value:copy(\&value) }/'
    reject 's/vec_push(\&mut map.rows,row);/vec_push(\&mut map.rows,row); vec_push(\&mut map.rows,row);/'
    reject 's/{ key:key,value:value }/{ key:key,value:key }/'
    reject 's/vec_remove(\&mut map.rows,i)/vec_remove(\&map.rows,i)/'
    reject 's/vec_remove(\&mut map.rows,i)/vec_remove(\&mut map.rows,i+1)/'
    reject 's/vec_remove(\&mut map.rows,i)/vec_remove(\&mut map.rows,key)/'
    reject 's/slice_swap(\&mut map.rows/slice_swap(\&map.rows/'
done
# Companion postconditions and closed proposals are checked only by
# the checked compiler. The regular compiler checks the bodies above.
tool=$checked
reject 's/old(map).rows.len()/old(map).rows[0]/'
reject 's/example size(Map { rows:\[Binding { key:\[\],value:\[0\] }\] })/example size(Map { rows:[Binding { key:[],value:[256] }] })/'
reject 's/example contains(Map { rows:\[\] },b"")/example contains(Map { rows:[Binding { key:[] }] },b"")/'
reject 's/admits Some(Map { rows:\[Binding { key:\[\],value:\[0\] }\] })/admits Some(Map { rows:[Binding { key:[],value:[true] }] })/'
reject 's/example remove(Map { rows:\[\] } => Map { rows:\[\] },b"")/example remove(Map { rows:[] },b"")/'
for change in \
    's/example empty() admits Map { rows:\[\] }/example empty() forbids Map { rows:[] }/' \
    's/example size(Map { rows:\[\] }) != 1/example size(Map { rows:[] }) == 1/' \
    's/example remove(Map { rows:\[\] } => Map { rows:\[\] },b"") forbids true/example remove(Map { rows:[] } => Map { rows:[] },b"") admits true/'
do
    edit "$change"
    "$checked" <"$tmp/bad" >"$tmp/code.c"
    examples
    rc=0
    "$tmp/app" >"$tmp/result" 2>&1 || rc=$?
    test "$rc" = 101 || fail "accepted false proposal $change"
    grep -Fq 'Makoto runtime check failed' "$tmp/result" || fail "trap $change"
done
echo 'Matched both locked byte map builds and 128 examples. Rejected malformed rows, invalid loans, repeated moves and three false proposals.'
