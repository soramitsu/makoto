#!/bin/sh
# Optional rows retain the identity and ownership of their vector elements.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional record vector failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -DMAKOTO_TEST -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then fail "missing $1"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "accepted $1"
    grep -q 'unsupported or invalid' "$tmp/error" || fail "diagnostic $1"
}
trap_bad() {
    mutate "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "status $rc on $1"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "runtime $1"
}
cat > "$tmp/owner" <<'MKT'
struct Row { value: usize, end: bool }
struct Other { value: usize, end: bool }
fn build(n: usize) -> Option<Vec<Row>> uses alloc
    ensures match result { Some(data) => data.len() == n, None => true, }
{
    if n > 2 { return None; }
    let mut rows: Vec<Row> = vec_new();
    let ok = vec_try_reserve(&mut rows, n);
    if !ok { return None; }
    if n > 0 { vec_push(&mut rows, Row { value: n, end: true }); }
    if n > 1 { return None; }
    Some(rows)
}
fn read(n: usize) -> usize uses alloc {
    let slot: Option<Vec<Row>> = build(n);
    let result_rows: Vec<Row> = match slot {
        Some(values) => values,
        None => { return 9; }
    };
    result_rows.len()
}
fn main() uses alloc {
    assert read(0) == 0;
    assert read(1) == 1;
    assert read(2) == 9;
    assert read(3) == 9;
    let discarded: Option<Vec<Row>> = build(1);
}
MKT
sed 's/^struct /#[derive(Copy)] struct /;s/    result_rows.len()/    if n == 1 { let first = result_rows[0]; assert first.value == n \&\& first.end; } result_rows.len()/' "$tmp/owner" > "$tmp/copy"
cat > "$tmp/proposals" <<'MKT'
mod rows;
fn main() {}
#file rows
pub fn make(text: &[u8]) -> Option<Vec<Row>> {
    if text.len() == 0 { return None; }
    let mut out: Vec<Row> = vec_new();
    if !vec_try_reserve(&mut out, 1) { return None; }
    vec_push(&mut out, Row { n: text.len() });
    Some(out)
}
#spec rows
pub struct Row { pub n: usize }
pub struct Other { pub n: usize }
pub fn make(text: &[u8]) -> Option<Vec<Row>> uses alloc
    ensures match result { Some(fields) => text.len() > 0 && fields.len() == 1, None => true, };
example make(b"a") admits Some([Row { n: 1 }]);
example make(b"") admits None;
example make(b"a") forbids Some([]);
example make(b"a") forbids Some([Row { n: 1 },Row { n: 2 }]);
MKT
cat > "$tmp/qualified" <<'MKT'
mod table;
mod other;
fn build(n: usize) -> Option<Vec<table::Row>> uses alloc {
    if n == 0 { return None; }
    let mut rows: Vec<table::Row> = vec_new();
    if !vec_try_reserve(&mut rows, 1) { return None; }
    vec_push(&mut rows, table::Row { value: n });
    Some(rows)
}
fn read(n: usize) -> usize uses alloc {
    let slot: Option<Vec<table::Row> > = build(n);
    let rows: Vec<table::Row> = match slot {
        Some(items) => items,
        None => { return 9; }
    };
    rows[0].value
}
fn main() uses alloc {
    assert read(0) == 9;
    assert read(3) == 3;
}
#file table
#file other
#spec table
pub struct Row { pub value: usize }
#spec other
pub struct Row { pub value: usize }
MKT
for tool in "$seed" "$checked"; do
    cp "$tmp/qualified" "$tmp/source"
    build "$tmp/source"
    "$tmp/out"
    reject 's/slot: Option<Vec<table::Row>/slot: Option<Vec<other::Row>/'
    reject 's/-> Option<Vec<table::Row>>/-> Option<Vec<other::Row>>/'
    reject 's/table::Row/missing::Row/g'
    reject 's/table::Row/table::sub::Row/g'
    reject 's/pub struct Row/struct Row/'
    reject 's/Option<Vec<table::Row>>/Option<Vec<table::Row>/'
    reject 's/Option<Vec<table::Row>>/Option<Vec<u8::Row>>/'
    for fixture in owner copy proposals; do
        cp "$tmp/$fixture" "$tmp/source"
        build "$tmp/source"
        "$tmp/out"
        if [ "$fixture" = proposals ];then continue;fi
        reject 's/let mut rows:/let rows:/'
        reject 's/slot: Option<Vec<Row>>/slot: Option<Vec<Other>>/'
        reject 's/result_rows: Vec<Row>/result_rows: Vec<Other>/'
        reject 's/Some(values) => values/Some(values) => slot/'
        reject 's/Some(rows)/Some(n)/'
        reject 's/Row { value: n/Other { value: n/'
        reject 's/Row { value: n/Row { value: true/'
        reject 's/None => { return 9; }/None => vec_new()/'
        reject 's/^    let slot: /    let mut slot: /'
        reject 's/let result_rows:/let copy = slot; let result_rows:/'
        reject 's/result_rows.len()/let moved: Option<Vec<Row>> = slot; result_rows.len()/'
        reject 's/result_rows.len()/let copy: Vec<Row> = result_rows; result_rows.len()/'
        reject 's/fn read(n: usize) -> usize uses alloc/fn read(n: usize) -> usize/'
        reject 's/fn build(n: usize)/fn build(n: usize, bad: Option<Vec<Row>>)/'
        if [ "$fixture" = owner ]; then
            reject 's/result_rows.len()/let copy = result_rows[0]; result_rows.len()/'
        fi
    done
done
tool=$checked
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -eq 4 ] || fail 'proposal count'
trap_bad 's/admits Some(\[Row { n: 1 }\])/admits Some([])/'
trap_bad 's/forbids Some(\[\])/forbids Some([Row { n: 0 }])/'
reject 's/Some(\[Row { n: 1 }\])/Some([Other { n: 1 }])/'
reject 's/Some(\[Row { n: 1 }\])/Some([Row { n: true }])/'
reject 's/Some(\[Row { n: 1 }\])/Some([Row { bad: 1 }])/'
reject 's/fields.len()/unknown.len()/'
reject 's/Some(\[\])/Some([], [])/'
printf 'Optional record vectors, consuming matches, proposal checks and refusals passed.\n'
