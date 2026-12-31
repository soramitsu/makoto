#!/bin/sh
# Resolve a whole standard module in the binary's root import list.
set -eu
driver=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-module-import.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
p=$tmp/client
mkdir -p "$p/src"
cat > "$p/Kamotsu.toml" <<'TOML'
[package]
name = "module_import"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
io = true
TOML
main=$p/src/main.mkt
cat > "$tmp/original" <<'MKT'
use std::bytes::equal;
use std /* bind */ :: csv;
use std::decimal;
fn main() uses io {
    // use std::csv; csv::field
    let item = match csv::field(b"17,3", 0) {
        Some(x) => x,
        None => { return; }
    };
    assert item.end == 2;
    assert decimal::parse_u64(b"17") == Some(17);
    assert equal(b"csv::field",b"csv::field");
    print_uint(item.next as u64);
}
MKT
cp "$tmp/original" "$main"
"$driver" lock "$p" > "$tmp/pin"
"$driver" locked "$p" "$tmp/pin" > "$tmp/input"
"$driver" source "$p" | cmp - "$tmp/input"
grep -Fq '__std_csv::field(b"17,3", 0)' "$tmp/input"
grep -Fq '__std_decimal::parse_u64(b"17")' "$tmp/input"
grep -Fq '// use std::csv; csv::field' "$tmp/input"
grep -Fq 'equal(b"csv::field",b"csv::field")' "$tmp/input"
test "$(grep -c '^#file __std_csv$' "$tmp/input")" = 1
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/pin" > "$tmp/app.c"
    "$driver" "$mode" "$p" | cmp - "$tmp/app.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/app.c" -o "$tmp/app"
    test "$("$tmp/app")" = 3
done
refuse() {
    rc=0
    "$driver" "$@" > "$tmp/out" 2> "$tmp/log" || rc=$?
    test "$rc" = 1 && test ! -s "$tmp/out" && grep -q 'makoto-package:' "$tmp/log" || {
        echo "Expected rejection for $edit in $1" >&2
        exit 1
    }
}
echo 'fn marker() {}' > "$p/src/csv.mkt"
for edit in '2p' '2s/csv/absent_module/' '2s/ csv;/ csv as other;/' \
    '2s/ csv;/ csv:;/' '1s/::equal/::csv/' '3s/decimal;/decimal::csv;/' \
    '1s/^/mod csv; /' 's/^fn main() uses io {/fn main() uses io { use std::csv;/'; do
    sed "$edit" "$tmp/original" > "$main"
    if cmp -s "$main" "$tmp/original"; then exit 1; fi
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/pin"
done
edit=trivia
sed 's/bind/bound/' "$tmp/original" > "$main"
refuse locked "$p" "$tmp/pin"
"$driver" source "$p" | cmp - "$tmp/input"
echo 'Standard module imports passed both locked builds, eight refusals and a changed source pin.'
