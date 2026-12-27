#!/bin/sh
# Build and run the unmodified language_tags library and its conformance
# package. The original root refers to the parent package by path "..".
set -eu
compiler=${1:?supply a bootstrap compiler}
package=${2:?supply a package driver}
checked=${3:?supply a checked compiler}
here=$(dirname "$0")
src=${LANGUAGE_TAGS_DIR:-"$here/../libraries/language_tags"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tags.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    printf 'language_tags check failed (%s)\n' "$1" >&2
    exit 1
}

# Each of the first eleven records covers one or more of the fourteen
# companion examples. Further records check wildcards, malformed values,
# rounded qualities, grandfathered tags, Unicode spaces and slice bounds.
{
    printf '\001\000\005en\011 ~'
    printf '\001\000\003e\303\251'
    printf '\001\000\002en'
    printf '\001\000\000'
    printf '\002\000\005en-US'
    printf '\002\000\005en_US'
    printf '\002\000\003en-'
    printf '\003\000\004 ja\012'
    printf '\003\000\003 j_'
    printf '\004\000\010\000\002\002enEn-'
    printf '\004\000\010\000\003\002enEn-'
    printf '\001\000\057*, en;q=0.5, bad_, niu;q=0.251, ja;q=1.1, *;Q=0'
    printf '\002\000\012zh-Hant-TW'
    printf '\002\000\011i-klingon'
    printf '\002\000\010x-pirate'
    printf '\002\000\004en-u'
    printf '\002\000\012de-CH-1901'
    printf '\002\000\012en-x-a-b-c'
    printf '\003\000\014\342\200\211NIU-NU\343\200\200'
    printf '\003\000\004\302\240\302\205'
    printf '\004\000\010\001\003\002en:EN'
    printf '\004\000\010\003\002\002en:EN'
    printf '\004\000\010\000\004\002en:EN'
    printf '\001\000\045fr,ja;q=0.002,zh-CN;q=0.999,en;q=5e-1'
} > "$tmp/records"
cat > "$tmp/expected" <<'OUT'
V 5
V 1
V 2 0,0,2,2,1000,2
V 0
T 1 0 5 2
T 0 0 0 0
T 0 0 0 0
T 1 1 3 3
T 0 0 0 0
Q 1
Q 0
V 47 1,0,1,1,1000,2 0,3,5,5,500,12 0,19,22,22,250,31 1,42,43,43,0,47
T 1 0 10 2
T 1 0 9 9
T 1 0 8 8
T 0 0 0 0
T 1 0 10 2
T 1 0 10 2
T 1 3 9 6
T 0 0 0 0
Q 1
Q 0
Q 0
V 37 0,0,2,2,1000,3 0,3,5,5,2,14 0,14,19,16,999,28 0,28,30,30,500,37
OUT

host_build() {
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/program.c" -o "$tmp/program"
}

for target in library conformance; do
    dir=$src
    if [ "$target" = conformance ]; then dir=$src/conformance; fi
    "$package" lock "$dir" > "$tmp/$target.lock"
    "$package" locked "$dir" "$tmp/$target.lock" > "$tmp/input"
    "$package" source "$dir" > "$tmp/discovered"
    cmp "$tmp/input" "$tmp/discovered"
    "$package" build-locked "$dir" "$tmp/$target.lock" > "$tmp/locked.c"
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    cmp "$tmp/locked.c" "$tmp/program.c"
    for mode in ordinary checked; do
        if [ "$mode" = checked ]; then "$checked" < "$tmp/input" > "$tmp/program.c"; fi
        host_build
        "$tmp/program" < "$tmp/records" > "$tmp/out"
        if [ "$target" = conformance ]; then
            cmp "$tmp/expected" "$tmp/out"
            status=0
            printf '\002\000\005en' | "$tmp/program" > "$tmp/out" || status=$?
            [ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] || fail "truncated $mode"
        else
            [ ! -s "$tmp/out" ] || fail "library $mode"
            if [ "$mode" = checked ]; then
                [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq 14 ] || fail 'example count'
                "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$tmp/program.c" -o "$tmp/tests"
                "$tmp/tests" || fail 'contract examples'
            fi
        fi
    done
done

# The checked entry executes all five models through public and private
# contracts, including the quantified operands of short-circuit tests.
for mutation in \
    's/ensures result == span_eq_ci/ensures result != span_eq_ci/' \
    's/forall |i in s\.\.e| tag_byte/forall |i in s..e| !tag_byte/' \
    's/ensures result.ok ==> result.start == 0/ensures result.ok ==> result.start != 0/' \
    's/ensures !result.found ==> result == NO_ITEM/ensures !result.found ==> result != NO_ITEM/' \
    's/ensures result as int == lower/ensures result as int != lower/' \
    's/invariant forall |j in 0\.\.i| visible_byte/invariant forall |j in 0..i| !visible_byte/'
do
    sed "$mutation" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/input" "$tmp/changed"; then fail "$mutation"; fi
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    host_build
    status=0
    "$tmp/program" < "$tmp/records" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" -eq 101 ] || fail "$mutation"
    grep -q 'Makoto runtime check failed' "$tmp/err" || fail "$mutation"
done

reject() {
    status=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || status=$?
    [ "$status" -eq 1 ] || fail "$1"
}
record='#[derive(Copy)] struct Row { flag: bool, count: u16, }'
reject duplicate '#[derive(Copy)] struct Row { a: u8, a: u8 } fn main() {}'
reject bad-derive '#[derive(Unknown)] struct Row { a: u8 } fn main() {}'
reject missing "$record fn f() -> Row { Row { flag: true } } fn main() {}"
reject wrong-field "$record fn f() -> Row { Row { flag: true, size: 1 } } fn main() {}"
reject wrong-type "$record fn f() -> Row { Row { flag: true, count: false } } fn main() {}"
reject stale-field "$record fn f(r: Row) -> u16 { r.size } fn main() {}"
reject hidden 'mod x; fn main() { let r = x::get(); assert r.ok; } #file x
#[derive(Copy)] pub struct Row { ok: bool } pub fn get() -> Row { Row { ok: true } }'
reject private 'mod x; use x::Row; fn main() {} #file x #[derive(Copy)] struct Row { ok: bool }'
reject missing-import 'mod x; fn f(r: Row) {} fn main() {} #file x #[derive(Copy)] pub struct Row { pub ok: bool }'
reject wrong-length 'const A: [u8; 1] = b"AB"; fn main() {}'
reject missing-io 'fn main() { let b: Option<u8> = read_byte(); }'
reject wrong-read 'fn main() uses io { let b: Option<u16> = read_byte(); }'

# Lock checks use an isolated copy of the original relative layout.
lib=$tmp/parent
app=$lib/conformance
mkdir -p "$lib/src" "$app/src"
cp "$src/Kamotsu.toml" "$lib/"
cp "$src"/src/language_tags*.mkt "$lib/src/"
cp "$src/conformance/Kamotsu.toml" "$app/"
cp "$src/conformance/src/main.mkt" "$app/src/"
"$package" locked "$app" "$tmp/conformance.lock" > "$tmp/copy"
cmp "$tmp/input" "$tmp/copy"
refuse() {
    code=0
    "$package" "$@" > "$tmp/refused" 2> "$tmp/err" || code=$?
    [ "$code" -eq 1 ] && [ ! -s "$tmp/refused" ] || fail "package $1"
}
for file in "$lib"/src/*.mkt "$lib/Kamotsu.toml" "$app/src/main.mkt" "$app/Kamotsu.toml"; do
    cp "$file" "$tmp/before"
    printf '\n' >> "$file"
    refuse locked "$app" "$tmp/conformance.lock"
    refuse build-locked "$app" "$tmp/conformance.lock"
    cp "$tmp/before" "$file"
done

# Retain both parent steps on an ascending path. Give the two valid
# targets distinct contents so accidental aliasing cannot go unnoticed.
for candidate in "$tmp" "$tmp/sibling"; do
    mkdir -p "$candidate/src"
    cat > "$candidate/Kamotsu.toml" <<'TOML'
[package]
name = "extra"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[library]
modules = ["extra"]
TOML
    value=42
    if [ "$candidate" = "$tmp/sibling" ]; then value=43; fi
    printf 'pub fn extra_value() -> u8 { %d }\n' "$value" > "$candidate/src/extra.mkt"
    "$package" source "$candidate" > "$tmp/valid"
done
for route in '..' '../sibling'; do
    printf '\n[dependencies]\nextra = { path = "%s" }\n' "$route" >> "$lib/Kamotsu.toml"
    target=$lib/$route
    "$package" source "$app" > "$tmp/climb"
    grep -Fx -f "$target/src/extra.mkt" "$tmp/climb" > /dev/null || fail "wrong parent $route"
    "$package" lock "$app" > "$tmp/climb.lock"
    "$package" locked "$app" "$tmp/climb.lock" > "$tmp/known"
    cmp "$tmp/known" "$tmp/climb"
    refuse locked "$app" "$tmp/conformance.lock"
    printf '\n' >> "$target/src/extra.mkt"
    refuse locked "$app" "$tmp/climb.lock"
    sed 's/name = "extra"/name = "unrelated"/' "$target/Kamotsu.toml" > "$tmp/changed"
    cp "$tmp/changed" "$target/Kamotsu.toml"
    refuse source "$app"
    refuse lock "$app"
    sed 's/name = "unrelated"/name = "extra"/' "$tmp/changed" > "$target/Kamotsu.toml"
    cp "$src/Kamotsu.toml" "$lib/"
done

# A normal child resolves beneath a parent. A reverse edge to that
# parent is a cycle even though its spelling changes along this route.
mkdir -p "$lib/child/src"
cp "$tmp/sibling/Kamotsu.toml" "$lib/child/"
cp "$tmp/sibling/src/extra.mkt" "$lib/child/src/"
printf '\n[dependencies]\nextra = { path = "child" }\n' >> "$lib/Kamotsu.toml"
"$package" lock "$app" > "$tmp/nested.lock"
"$package" locked "$app" "$tmp/nested.lock" > "$tmp/nested"
refuse locked "$app" "$tmp/conformance.lock"
printf '\n[dependencies]\nlanguage_tags = { path = ".." }\n' >> "$lib/child/Kamotsu.toml"
refuse source "$app"
refuse lock "$app"
refuse locked "$app" "$tmp/nested.lock"
cp "$src/Kamotsu.toml" "$lib/"
"$package" locked "$app" "$tmp/conformance.lock" > "$tmp/copy"
cmp "$tmp/input" "$tmp/copy"
printf 'Makoto language_tags, conformance vectors and parent dependency tests passed\n'
