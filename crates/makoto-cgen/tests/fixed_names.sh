#!/bin/sh
# No fixed C name that the Rust code generator can put in a translation unit,
# or link with it, may be a name that a generated family can produce.
# usage: fixed_names.sh [SOURCE_DIRECTORY]
# This reads the generator's string literals and its .c and .h files as text.
# It checks known sources first. MAKOTO_TOOLS holds makoto-seed.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$here/../../..
source=${1:-$here/../src}
work=$(mktemp -d "${TMPDIR:-/tmp}/fixed-names.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "failed: $1" >&2; exit 1; }
[ -d "$source" ] || fail "no directory $source"
sh "$root/toolchain/build-tool.sh" "${MAKOTO_TOOLS:-$root/target/toolchain}/makoto-seed" \
    "$here/fixed_names.mkt" "$work/scan" \
    --std 'bytes utf8 byte_fields fs file_args source_tokens rust_tokens little_endian hex json byte_writer'

# usage: names DIRECTORY OUTPUT
# Test expectations are never emitted.
names() {
    (cd "$1" && find . -name emission_tests -prune -o ! -type d \
        \( -name '*.rs' ! -name '*_tests.rs' -o -name '*.c' -o -name '*.h' \) -print) |
        sed 's|^\./||' | LC_ALL=C sort > "$work/list"
    [ -s "$work/list" ] || fail "no sources in $1"
    # Source names have no spaces. The scan refuses the pieces of one that does.
    # shellcheck disable=SC2046
    "$work/scan" "$1" $(cat "$work/list") > "$work/rows" || return 1
    LC_ALL=C sort -u "$work/rows" > "$2"
}
# usage: expect NAME < ROWS, for the sources in $work/case
expect() {
    names "$work/case" "$work/got" || fail "$1: refused"
    cmp - "$work/got" || fail "$1"
    rm -r "$work/case"
    mkdir "$work/case"
}
refuse() {
    if names "$work/case" "$work/got" 2> /dev/null; then fail "accepted $1"; fi
    rm -r "$work/case"
    mkdir "$work/case"
}
mkdir "$work/case"

# Names that a numbered family produces.
printf 'mk_resume0: mk_device_42(); mk_batch64_42(); mk_resume_task();' > "$work/case/test.c"
expect 'numbered names' <<'ROWS'
fixed mk_batch64_42 test.c
fixed mk_device_42 test.c
fixed mk_resume0 test.c
fixed mk_resume_task test.c
reachable: mk_batch64_42 (test.c) is a mk_batch{N} name
reachable: mk_device_42 (test.c) is a mk_device_{N} name
reachable: mk_resume0 (test.c) is a mk_resume{N} name
ROWS

# The name that broke the 128-bit prelude, beside test-only strings.
cat > "$work/case/int128.rs" <<'CASE'
/// "mk_s7" in a comment
pub const P: &str = r#"typedef unsigned __int128 mk_u128;
typedef __int128 mk_s128;
"#;
fn f() -> String { format!("mk_s{}", 3) }
fn g() -> char { '"' }
#[test]
fn t() { assert_eq!("mk_a5", ""); }
#[cfg(test)]
mod tests { const T: &str = "mk_e4 {"; }
CASE
printf 'typedef struct { int x; } mk_vec_uint8_t;\nint mk_rt_ok(void);\n' > "$work/case/rt.h"
expect 'the old prelude name' <<'ROWS'
fixed mk_rt_ok rt.h
fixed mk_s128 int128.rs
fixed mk_u128 int128.rs
fixed mk_vec_uint8_t rt.h
reachable: mk_s128 (int128.rs) is a mk_s{N} name
reachable: mk_vec_uint8_t (rt.h) is a mk_vec_{type} name
template mk_s int128.rs
ROWS

# A test attribute hides its own item only.
cat > "$work/case/items.rs" <<'CASE'
const BEFORE: &str = "mk_x1";
#[test]
#[ignore]
fn fixture() { if true { check("mk_opt_mk_a2_mk_s0"); } check("mk_s0"); }
#[cfg(not(test))]
fn emit() -> &'static str { "mk_x2" }
#[test]
#[should_panic(expected = "mk_s2")]
fn t() { if x { f("mk_s3"); } g("mk_s4"); }
const B: &str = "mk_x3";
#[ignore]
#[test]
fn u() { h("mk_s6"); }
#[cfg(any(test, unix))]
const D: &str = "mk_x4";
#[cfg(test)]
use other::name;
#[inline]
fn test() -> &'static str { "mk_x5" }
CASE
mkdir "$work/case/emission_tests"
printf 'const A: &str = "mk_s9";\n' | tee "$work/case/emission_tests/a.rs" > "$work/case/more_tests.rs"
expect 'test-only items' <<'ROWS'
fixed mk_x1 items.rs
fixed mk_x2 items.rs
fixed mk_x3 items.rs
fixed mk_x4 items.rs
fixed mk_x5 items.rs
ROWS

# A doubled brace is C text. A template must belong to a listed family.
cat > "$work/case/names.rs" <<'CASE'
fn a() { format!("mk_odd{n} mk_vec_{ty} mk_plain{{ }}\nmk_bulk_copy8 mk_drop_bool mk_drop_all mk_s"); }
fn b() { f(br##"mk_y1 "# mk_y2"##, '\'', '"', "\"mk_y3", r"mk_y4\"); }
CASE
expect 'templates and literals' <<'ROWS'
fixed mk_bulk_copy8 names.rs
fixed mk_drop_all names.rs
fixed mk_drop_bool names.rs
fixed mk_plain names.rs
fixed mk_s names.rs
fixed mk_y1 names.rs
fixed mk_y2 names.rs
fixed mk_y3 names.rs
fixed mk_y4 names.rs
reachable: mk_bulk_copy8 (names.rs) is a mk_bulk_{kind}{bits} name
reachable: mk_drop_bool (names.rs) is a mk_drop_{type} name
template mk_odd names.rs
template mk_vec_ names.rs
unknown template mk_odd names.rs
ROWS

# A source that cannot be read to its end must not pass as a clean one.
printf 'const A: &str = "mk_s1;\n' > "$work/case/a.rs"
refuse 'an unfinished string'
printf '#[cfg(test)]\nmod tests { fn f() {}\n' > "$work/case/a.rs"
refuse 'an unfinished test item'
printf 'struct S { #[cfg(test)] x: u8 }\nconst A: &str = "mk_s1";\n' > "$work/case/a.rs"
refuse 'a test item with no end of its own'
printf 'int mk_\377;\n' > "$work/case/a.c"
refuse 'text that is not UTF-8'

names "$source" "$work/found" || fail "cannot scan $source"
if grep -E '^(reachable:|unknown template) ' "$work/found" >&2; then
    fail 'a generated family can produce a fixed name, or belongs to no listed family'
fi
# The scan must see the names that matter.
for name in mk_u128 mk_unit mk_rt_spawn mk_os_open mk_world_random mk_pending_copy mk_vec_grow; do
    grep -q "^fixed $name " "$work/found" || fail "the scan missed $name"
done
for name in mk_s mk_e mk_fn mk_a mk_vec_ mk_bulk_ mk_resume mk_device_ mk_batch; do
    grep -q "^template $name " "$work/found" || fail "the scan missed the template $name"
done
total() { sed -n "s/^$1 \([^ ]*\) .*/\1/p" "$work/found" | sort -u | wc -l | tr -d ' '; }
echo "$(total fixed) fixed names and $(total template) templates, none reachable"
if [ -n "${FIXED_NAMES_ROWS:-}" ]; then cp "$work/found" "$FIXED_NAMES_ROWS"; fi
