#!/bin/sh
# A local module may call a directly declared private dependency. Its
# signatures and companion must remain independent of private owners.
set -eu
driver=${1:?expected a package driver}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-local-surfaces.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
p=$tmp/client
mkdir -p "$p/src" "$p/dep/src"
cat > "$p/Kamotsu.toml" <<'TOML'
[package]
name = "client"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.2.0"
[dependencies]
dep = { path = "dep" }
TOML
cat > "$p/dep/Kamotsu.toml" <<'TOML'
[package]
name = "dep"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[library]
modules = ["numbers"]
TOML
echo 'pub fn value() -> usize { 42 }' > "$p/dep/src/numbers.mkt"
cat > "$p/dep/src/numbers.spec.mkt" <<'MKT'
#[derive(Copy)]
pub struct Tag { pub n: usize }
pub fn value() -> usize ensures result == 42;
MKT
cat > "$p/src/main.mkt" <<'MKT'
mod local;
fn main() { let n = local::answer(); assert n == 42; }
MKT
body=$p/src/local.mkt
spec=$p/src/local.spec.mkt
cat > "$tmp/body" <<'MKT'
use numbers::value;
// numbers::Tag is a comment
pub fn answer() -> usize { value() }
MKT
echo 'pub fn answer() -> usize ensures result == 42;' > "$tmp/spec"
reset_sources() {
    cp "$tmp/body" "$body"
    cp "$tmp/spec" "$spec"
    rm -f "$p/src/local.proof.mkt"
}
refuse() {
    status=0
    "$driver" "$@" > "$tmp/out" 2> "$tmp/log" || status=$?
    if [ "$status" != 1 ] || [ -s "$tmp/out" ] || ! grep -q 'makoto-package:' "$tmp/log"; then
        echo "Expected private surface refusal at $testcase ($1)" >&2
        exit 1
    fi
}
reset_sources
"$driver" lock "$p" > "$tmp/lock"
"$driver" locked "$p" "$tmp/lock" > "$tmp/input"
"$driver" source "$p" | cmp - "$tmp/input"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/lock" > "$tmp/code.c"
    "$driver" "$mode" "$p" | cmp - "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/app"
    "$tmp/app"
done
for testcase in signature imported record alias companion implementation proof; do
    reset_sources
    case $testcase in
        signature) echo 'pub fn expose(tag: numbers::Tag) -> usize { tag.n }' >> "$body" ;;
        imported)
            echo 'use numbers::Tag;' > "$body"
            cat "$tmp/body" >> "$body"
            echo 'pub fn expose(tag: Tag) -> usize { tag.n }' >> "$body" ;;
        record)
            echo 'struct Hidden { tag: numbers::Tag }' >> "$body"
            echo 'pub fn expose(h: Hidden) -> usize { h.tag.n }' >> "$body" ;;
        alias) echo 'type Alias = numbers::Tag;' >> "$body" ;;
        companion) echo 'pub fn answer() -> usize ensures result == numbers::value();' > "$spec" ;;
        implementation) echo 'pub fn answer() -> usize ensures result == value();' > "$spec" ;;
        proof) echo 'use numbers::claim;' > "$p/src/local.proof.mkt" ;;
    esac
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/lock"
done
reset_sources
cat > "$tmp/root" <<'MKT'
mod local;
use local::answer;
use numbers::value;
fn identity(n: usize) -> usize requires n == 42 ensures result == n { n }
fn main() { assert answer() == identity(value()); }
MKT
cp "$tmp/root" "$p/src/main.mkt"
"$driver" lock "$p" > "$tmp/import"
test -s "$tmp/import"
if cmp -s "$tmp/import" "$tmp/lock"; then exit 1; fi
"$driver" locked "$p" "$tmp/import" > "$tmp/linked"
grep -Fxq 'use local::answer;' "$tmp/linked"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/import" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/app"
    "$tmp/app"
done
for testcase in ghost::value local2::answer 'local::*' 'local::answer::item' 'local::answer as imported'; do
    sed "s/local::answer/$testcase/" "$tmp/root" > "$p/src/main.mkt"
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/import"
done
for testcase in root_alias root_companion root_pub; do
    reset_sources
    sed '/^use numbers::value;/a\
use numbers::Tag;
' "$tmp/root" > "$p/src/main.mkt"
    case $testcase in
        root_alias) echo 'pub fn leaked(t: Tag) -> usize { t.n }' >> "$body" ;;
        root_companion) echo 'pub fn leaked(t: Tag) -> usize;' >> "$spec" ;;
        root_pub) echo 'pub fn leaked(t: Tag) -> usize { t.n }' >> "$p/src/main.mkt" ;;
    esac
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/import"
done
# Keep both declaration orders in the lock. The same ordered input
# must reach the compiler, including comments and a forward import.
echo 'pub fn other() -> usize { 43 }' > "$p/src/second.mkt"
echo 'pub fn other() -> usize ensures result == 43;' > "$p/src/second.spec.mkt"
for layout in grouped mixed; do
    {
        echo 'mod local;'
        if [ "$layout" = grouped ]; then echo 'mod second;'; fi
        echo '// mod ignored; use unknown::other;'
        echo 'use second::other;'
        if [ "$layout" = mixed ]; then echo 'mod second;'; fi
        sed '1d;s/assert answer()/assert other() == 43; assert answer()/' "$tmp/root"
    } > "$p/src/main.mkt"
    "$driver" lock "$p" > "$tmp/$layout.lock"
    "$driver" locked "$p" "$tmp/$layout.lock" > "$tmp/$layout.input"
    "$driver" source "$p" | cmp - "$tmp/$layout.input"
    for mode in build build-checked; do
        "$driver" "$mode-locked" "$p" "$tmp/$layout.lock" > "$tmp/$layout.$mode"
        if [ "$layout" = mixed ]; then
            cmp "$tmp/grouped.$mode" "$tmp/mixed.$mode"
            "${CC:-cc}" -x c -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/mixed.$mode" -o "$tmp/app"
            "$tmp/app"
        fi
    done
done
cmp "$tmp/grouped.input" "$tmp/mixed.input"
if cmp -s "$tmp/grouped.lock" "$tmp/mixed.lock"; then exit 1; fi
testcase=reorder
refuse locked "$p" "$tmp/grouped.lock"
cp "$p/src/main.mkt" "$tmp/mixed"
for testcase in 's/mod second;/mod local;/' 's/mod second;/mod second/' \
    's/use second::other;/use second::;/' 's/mod second;/fn before() {} mod second;/'; do
    sed "$testcase" "$tmp/mixed" > "$p/src/main.mkt"
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/mixed.lock"
done
# A private helper can have a contract. The companion may declare
# a public record and constant with no private reference.
reset_sources
cp "$tmp/root" "$p/src/main.mkt"
cat >> "$body" <<'MKT'
const WIDTH: usize = 3;
fn take(n: usize) -> usize requires n <= WIDTH { n }
pub fn count(tag: Label) -> usize { take(0) + tag.n }
MKT
cat >> "$spec" <<'MKT'
pub const LIMIT: usize = 4;
pub struct Label { pub n: usize }
pub fn count(tag: Label) -> usize ensures result == tag.n;
MKT
"$driver" lock "$p" > "$tmp/record.lock"
"$driver" locked "$p" "$tmp/record.lock" > "$tmp/record.input"
"$driver" source "$p" | cmp - "$tmp/record.input"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/record.lock" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/app"
    "$tmp/app"
done
cp "$spec" "$tmp/record.spec"
cp "$body" "$tmp/record.body"
for testcase in qualified_field private_use private_width private_call private_result inline; do
    cp "$tmp/record.spec" "$spec"
    cp "$tmp/record.body" "$body"
    case $testcase in
        qualified_field) echo 'pub struct Bad { pub t: numbers::Tag }' >> "$spec" ;;
        private_use) echo 'pub const Bad: usize = value();' >> "$spec" ;;
        private_width) echo 'pub struct Bad { pub t: [u8; WIDTH] }' >> "$spec" ;;
        private_call) echo 'pub const Bad: usize = take(1);' >> "$spec" ;;
        private_result) echo 'pub fn bad() -> usize ensures result == take(0);' >> "$spec" ;;
        inline) echo 'pub fn bad() -> usize ensures result == value() { 42 }' >> "$body" ;;
    esac
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/record.lock"
done
# The spelling alone does not authorize a qualified record. Only an
# earlier local interface with a checked public declaration can do so.
cp "$tmp/record.spec" "$spec"
cp "$tmp/record.body" "$body"
cat > "$p/src/second.mkt" <<'MKT'
use local::Label;
fn rows() -> usize { 3 }
pub fn count(rows: &Label) -> usize { rows.n }
MKT
cat > "$p/src/second.spec.mkt" <<'MKT'
pub fn count(rows: &local::Label) -> usize ensures result == rows.n;
MKT
cat > "$p/src/main.mkt" <<'MKT'
mod local;
mod second;
fn main() { let sample = local::Label { n: 42 }; assert second::count(&sample) == 42; }
MKT
"$driver" lock "$p" > "$tmp/sibling.lock"
"$driver" locked "$p" "$tmp/sibling.lock" > "$tmp/sibling.input"
"$driver" source "$p" | cmp - "$tmp/sibling.input"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/sibling.lock" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/app"
    "$tmp/app"
done
cp "$p/src/second.spec.mkt" "$tmp/sibling"
for testcase in numbers::Label local::Tag local::Label::field unknown::Label; do
    sed "s/local::Label/$testcase/" "$tmp/sibling" > "$p/src/second.spec.mkt"
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/sibling.lock"
done
cp "$tmp/sibling" "$p/src/second.spec.mkt"
testcase=private-helper
echo 'pub fn answer() -> usize ensures result == rows();' >> "$p/src/second.spec.mkt"
refuse lock "$p"
refuse source "$p"
refuse build-locked "$p" "$tmp/sibling.lock"
reset_sources
cp "$tmp/root" "$p/src/main.mkt"
echo 'spec fn same(n: int) -> bool { n == n }' >> "$spec"
proof=$p/src/local.proof.mkt
echo 'lemma reflexive(n: int) ensures same(n) {}' > "$proof"
"$driver" lock "$p" > "$tmp/lemma.pin"
"$driver" locked "$p" "$tmp/lemma.pin" > "$tmp/lemma"
"$driver" source "$p" | cmp - "$tmp/lemma"
grep -Fqx '#proof local' "$tmp/lemma"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$p" "$tmp/lemma.pin" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/app"
    "$tmp/app"
done
testcase=proof-pin
echo '// edited' >> "$proof"
refuse locked "$p" "$tmp/lemma.pin"
cp "$spec" "$tmp/model"
for testcase in model-import model-owner proof-import proof-owner proof-public; do
    cp "$tmp/model" "$spec"
    echo 'lemma reflexive(n: int) ensures same(n) {}' > "$proof"
    case $testcase in
        model-import) echo 'spec fn leak(n: int) -> bool { n == value() }' >> "$spec" ;;
        model-owner) echo 'spec fn leak(n: int) -> bool { n == numbers::value() }' >> "$spec" ;;
        proof-import) echo 'lemma leak() ensures value() == 42 {}' >> "$proof" ;;
        proof-owner) echo 'lemma leak() ensures numbers::value() == 42 {}' >> "$proof" ;;
        proof-public) echo 'pub lemma leak() {}' >> "$proof" ;;
    esac
    refuse lock "$p"
    refuse source "$p"
    refuse build-locked "$p" "$tmp/lemma.pin"
done
echo 'Strict local modules passed both orders, 26 surface checks, nine refusals and changed pins.'
