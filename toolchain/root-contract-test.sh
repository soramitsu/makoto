#!/bin/sh
# A binary has a real companion frame even without a local module.
set -eu
ulimit -c 0
driver=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-root-contract.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
p=$tmp/client
mkdir -p "$p/src"
cat > "$tmp/base" <<'TOML'
[package]
name = "root_contract"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
TOML
main=$p/src/main.mkt
api=$p/src/main.spec.mkt
proof=$p/src/main.proof.mkt
cp "$tmp/base" "$p/Kamotsu.toml"
cat > "$tmp/body" <<'MKT'
pub fn value(n: u8) -> u8 { n }
fn main() { let r = value(7); assert r == 7; }
MKT
cat > "$tmp/api" <<'MKT'
pub fn value(n: u8) -> u8 requires n < 10 ensures result == n;
example value(7) == 7;
example value(7) != 8;
MKT
cp "$tmp/body" "$main"
cp "$tmp/api" "$api"
refuse() {
    rc=0
    "$driver" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "Expected rejection for $edit in $1" >&2; exit 1; fi
    case $1 in
        build|build-checked) grep -q 'unsupported or invalid' "$tmp/err" ;;
        *) test ! -s "$tmp/out" && grep -q 'makoto-package:' "$tmp/err" ;;
    esac
}
pin() {
    "$driver" lock "$p" > "$tmp/pin"
    "$driver" locked "$p" "$tmp/pin" > "$tmp/input"
    "$driver" source "$p" | cmp - "$tmp/input"
    grep -Fxq '#spec main' "$tmp/input"
}
compile() {
    "$driver" "$mode-locked" "$p" "$tmp/pin" > "$tmp/main.c"
    "$driver" "$mode" "$p" | cmp - "$tmp/main.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/main.c" -o "$tmp/app"
}
run_trap() {
    rc=0
    "$tmp/app" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 101
    grep -q 'Makoto runtime check failed' "$tmp/err"
}
pin
for mode in build build-checked; do
    compile
    "$tmp/app"
    "${CC:-cc}" -std=c11 -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/main.c" -o "$tmp/test"
    "$tmp/test"
done
edit=precondition
sed 's/value(7); assert r == 7/value(10); assert r == 10/' "$tmp/body" > "$main"
refuse locked "$p" "$tmp/pin"
pin
for mode in build build-checked; do compile; run_trap; done
cp "$tmp/body" "$main"
pin
edit=postcondition
sed 's/requires n < 10 //;s/result == n/result != n/' "$tmp/api" > "$api"
refuse locked "$p" "$tmp/pin"
refuse build-locked "$p" "$tmp/pin"
refuse build-checked-locked "$p" "$tmp/pin"
pin
for mode in build build-checked; do compile; run_trap; done
cp "$tmp/api" "$api"
edit=lemma
echo 'lemma lower(n: int) requires n >= 0 ensures n >= 0 { assert n >= 0; }' > "$proof"
sed 's/fn main() {/fn main() { proof { lower(4); }/' "$tmp/body" > "$main"
pin
grep -Fxq '#proof main' "$tmp/input"
for mode in build build-checked; do compile; "$tmp/app"; done
echo '// change proof' >> "$proof"
refuse locked "$p" "$tmp/pin"
rm "$proof"
cp "$tmp/body" "$main"
for edit in '1p' '1s/value/unknown/' '1s/-> u8/-> u16/' '1s/n: u8/n: bool/' '1s/pub //' '2s/value/missing/' '1s/result == n/result == false/'; do
    sed "$edit" "$tmp/api" > "$api"
    refuse build "$p"
    refuse build-checked "$p"
done
for edit in 'd' '1s/^/mod fake; /' '1s/^/#spec main /' '1s/^/use hidden::x; /'; do
    sed "$edit" "$tmp/api" > "$api"
    refuse lock "$p"
    refuse source "$p"
done
cp "$tmp/api" "$api"
edit=missing
rm "$main"
refuse lock "$p"
refuse source "$p"
# A contract can import a public supplier's record for the body.
dep=$p/provider
mkdir -p "$dep/src"
cat > "$dep/Kamotsu.toml" <<'TOML'
[package]
name = "provider"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
[library]
modules = ["rows"]
TOML
cat > "$dep/src/rows.spec.mkt" <<'MKT'
#[derive(Copy)]
pub struct Row { pub n: u8 }
pub fn make(n: u8) -> Row ensures result.n == n;
example make(7) == Row { n: 7 };
example make(7) != Row { n: 8 };
MKT
echo 'pub fn make(n: u8) -> Row { Row { n: n } }' > "$dep/src/rows.mkt"
cat "$tmp/base" > "$tmp/public"
cat >> "$tmp/public" <<'TOML'
[dependencies]
provider = { path = "provider", visibility = "public" }
TOML
cp "$tmp/public" "$p/Kamotsu.toml"
cat > "$main" <<'MKT'
pub fn take(r: Row) -> u8 { r.n }
fn main() {
    let r = rows::make(7);
    let n = take(r);
    assert n == 7;
}
MKT
cat > "$tmp/rows" <<'MKT'
use rows::Row;
pub fn take(r: Row) -> u8 ensures result == r.n;
example take(Row { n: 7 }) == 7;
example take(Row { n: 7 }) != 8;
MKT
cp "$tmp/rows" "$api"
pin
for mode in build build-checked; do compile; "$tmp/app"; done
edit=private
sed 's/, visibility = "public"//' "$tmp/public" > "$p/Kamotsu.toml"
refuse lock "$p"
refuse source "$p"
refuse locked "$p" "$tmp/pin"
cp "$tmp/public" "$p/Kamotsu.toml"
for edit in '1d' '1p' '1s/Row/Absent/'; do
    sed "$edit" "$tmp/rows" > "$api"
    refuse build "$p"
    refuse build-checked "$p"
done
echo 'Binary contracts passed both code generators, example execution, traps and refusal controls.'
