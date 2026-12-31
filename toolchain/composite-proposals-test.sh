#!/bin/sh
# Constructor proposals for records, vectors and usize slices.
# Each test evaluates the declared postcondition.
set -eu
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-composite-examples.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
for tool do :; done
cat > "$tmp/input" <<'MKT'
mod storage;
fn main() {}
#file storage
pub fn table() -> Table {
    Table { values: vec_new(), children: vec_new(), order: vec_new() }
}
pub fn pool() -> Pool {
    Pool { bytes: vec_new(), ends: vec_new(), slots: vec_new() }
}
pub fn lift(a: Item) -> Summary {
    Summary { key: a.key, valid: true }
}
pub fn first(data: &[usize], dst: &mut [usize]) -> Summary {
    if data.len() == 0 || dst.len() == 0 {
        return Summary { key: 0, valid: false };
    }
    dst[0] = data[0];
    Summary { key: data[0], valid: true }
}
#spec storage
#[derive(Copy)]
pub struct Item { pub key: usize }
#[derive(Copy)]
pub struct Summary { pub key: usize, pub valid: bool }
pub struct Table {
    values: Vec<Vec<u8>>,
    children: Vec<Vec<usize>>,
    order: Vec<usize>,
}
pub struct Pool {
    bytes: Vec<u8>,
    ends: Vec<usize>,
    slots: Vec<usize>,
}
pub fn table() -> Table uses alloc
    ensures result.values.len() == 0 && result.children.len() == 0 && result.order.len() == 0;
pub fn pool() -> Pool uses alloc
    ensures result.bytes.len() == 0 && result.ends.len() == 0 && result.slots.len() == 0;
example table() admits Table { values: [], children: [], order: [] };
example table() forbids Table { values: [[255]], children: [], order: [] };
example table() forbids Table { values: [], children: [[300]], order: [] };
example table() forbids Table { values: [], children: [], order: [0] };
example pool() admits Pool { slots: [], bytes: [], ends: [] };
example pool() forbids Pool { slots: [], bytes: [1], ends: [] };
pub fn lift(a: Item) -> Summary
    ensures result.key == a.key && result.valid;
example lift(Item { key: 9 }) admits Summary { key: 9, valid: true };
example lift(Item { key: 7 }) forbids Summary { key: 7, valid: false };
pub fn first(data: &[usize], dst: &mut [usize]) -> Summary
    ensures result.valid == (data.len() > 0 && dst.len() > 0)
    ensures result.valid ==> result.key == data[0] && dst[0] == data[0];
example first([8], [0] => [8]) admits Summary { key: 8, valid: true };
example first([5], [0] => [4]) forbids Summary { key: 5, valid: true };
example first([], [] => []) == Summary { key: 0, valid: false };
example first([2], [0] => [2]) != Summary { key: 3, valid: true };
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    test "$(grep -c '^m_bool admitted=1;' "$tmp/code.c")" = 12
    set -- -std=c11 -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/program"
}
mutate() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then echo "Missing edit $1" >&2; exit 1; fi
}
build "$tmp/input"
"$tmp/program"
for change in '/255/s/forbids/admits/' '/300/s/forbids/admits/' '/order: \[0\]/s/forbids/admits/' '/bytes: \[1\]/s/forbids/admits/' 's/table() admits/table() forbids/' \
    '/key: 9/s/admits/forbids/' '/key: 7/s/forbids/admits/' 's/=> \[8\]/=> [6]/' 's/=> \[4\]/=> [5]/' 's/!= Summary/== Summary/'; do
    mutate "$change"
    build "$tmp/bad"
    rc=0
    "$tmp/program" > "$tmp/log" 2>&1 || rc=$?
    test "$rc" = 101 && grep -qx 'Makoto runtime check failed' "$tmp/log" || {
        echo "Expected failed example for $change" >&2; exit 1;
    }
done
for change in 's/255/256/' 's/300/true/' 's/\[\[255\]\]/[255]/' 's/\[\[300\]\]/[300]/' 's/order: \[0\]/missing: [0]/' 's/bytes: \[1\]/bytes: [256]/' \
    's/Item { key: 9/Item { key: false/' 's/Item { key: 7/Item { key: a.key/' 's/=> \[8\]/=> []/' 's/first(\[5\]/first([true]/'; do
    mutate "$change"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Invalid example accepted for $change" >&2; exit 1;
    }
done
echo 'Composite record proposals passed 12 checks, 10 rejections and 10 false proposal traps.'
