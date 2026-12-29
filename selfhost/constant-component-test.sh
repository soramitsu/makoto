#!/bin/sh
# Extract nested scalar and fixed-array fields of a module-level record constant.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-constant-component.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Constant field check failed ($1)" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod caller;
mod shapes;
fn main() uses io {
    print_uint(caller::sample() as u64);
}
#file caller
pub fn sample() -> usize {
    let mut copied: [u8; 3] = DEFAULT.inner.data;
    copied[0] = 9;
    let n: usize = DEFAULT.inner.size;
    let second: [u8; 3] = DEFAULT.inner.data;
    assert shapes::valid(DEFAULT.inner.data);
    n + copied[0] as usize + second[0] as usize
}
#file shapes
fn empty() {}
#spec caller
const DEFAULT: shapes::Outer = shapes::Outer {
    inner: shapes::Row { data: [3u8; 3], size: 3 },
};
pub fn sample() -> usize
    ensures shapes::valid(DEFAULT.inner.data)
    ensures result == 15;
example sample() == 15;
example sample() != 9;
#proof caller
lemma applied(value: shapes::Outer)
    requires shapes::valid(value.inner.data)
    ensures shapes::valid(DEFAULT.inner.data)
{
    assert shapes::valid(DEFAULT.inner.data);
}
#spec shapes
#[derive(Copy)] pub struct Row { pub data: [u8; 3], pub size: usize }
#[derive(Copy)] pub struct Outer { pub inner: Row }
pub spec fn valid(bytes: [u8; 3]) -> bool { bytes[0] == 3 && bytes[2] == 3 }
MKT
build() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -pthread -Werror=return-type "$@" "$tmp/case.c" -o "$tmp/program"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/mutant"
    if cmp -s "$tmp/source" "$tmp/mutant"; then fail "missing $1"; fi
    rc=0
    "$compiler" < "$tmp/mutant" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "accepted $1"
}
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/source" > "$tmp/case.c"
    build
    [ "$("$tmp/program")" = 15 ] || fail sample
    if [ "$compiler" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq 2 ] || fail count
        build -DMAKOTO_TEST
        "$tmp/program" || fail proposals
    fi
    while IFS= read -r change; do
        reject "$change"
    done <<'CHANGES'
s/pub inner: Row/inner: Row/
s/pub data: /data: /
s/pub size: /size: /
s/let second: \[u8; 3\]/let second: [u8; 2]/
s/let second: \[u8; 3\]/let second: [u32; 3]/
s/let n: usize/let n: u8/
s/let n: usize = /let DEFAULT: usize = 1; let n: usize = /
s/DEFAULT.inner.size;/DEFAULT.inner.missing;/
s/DEFAULT.inner.size;/DEFAULT.inner.size.foo;/
s/DEFAULT.inner.size;/DEFAULT.missing.size;/
s/= DEFAULT.inner.data;/= MISSING.inner.data;/
s/= DEFAULT.inner.data;/= \&DEFAULT.inner.data;/
s/= DEFAULT.inner.data;/= \&mut DEFAULT.inner.data;/
s/copied\[0\] = 9;/DEFAULT.inner.data[0] = 9;/
s/copied\[0\] = 9;/DEFAULT.inner.size = 9;/
s/valid(bytes: \[u8; 3\])/valid(bytes: [u8; 4])/
s/valid(bytes: \[u8; 3\])/valid(bytes: [u32; 3])/
CHANGES
done
sed 's/size: 3 }/size: 4 }/' "$tmp/source" > "$tmp/mutant"
"$checked" < "$tmp/mutant" > "$tmp/case.c"
build
rc=0
"$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
[ "$rc" -eq 101 ] || fail 'bad size'
echo 'Nested constant fields, independent copies, two checked examples, a trap and 17 refusals passed.'
