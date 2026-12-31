#!/bin/sh
# Optional non-Copy records, projected ranges and call-entry snapshots.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-owner.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() { echo "Optional owner failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
}
build() {
    "$compiler" < "$1" > "$tmp/program.c" || fail "$1"
    link
}
refused=0
traps=0
check_rejection() {
    for compiler in "$regular" "$checked"; do
        rc=0
        "$compiler" < "$tmp/bad" > "$tmp/program.c" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "accepted $1"
    done
    refused=$((refused + 1))
}
reject() {
    sed "$1" "$tmp/demo" > "$tmp/bad"
    if cmp -s "$tmp/demo" "$tmp/bad"; then fail "missing $1"; fi
    check_rejection "$1"
}
trap_case() {
    sed "$1" "$tmp/demo" > "$tmp/bad"
    if cmp -s "$tmp/demo" "$tmp/bad"; then fail "missing $1"; fi
    build "$tmp/bad"
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" = 101 ] || fail "missed $1"
    traps=$((traps + 1))
}

cat > "$tmp/demo" <<'MKT'
struct Buffer { data: Vec<u8>, words: Vec<usize> }
fn build(bytes: &[u8]) -> Option<Buffer> uses alloc
    ensures bytes.len() == 0 ==> match result {Some(_) => false, None => true,}
    ensures bytes.len() > 0 ==> match result {Some(b) => b.data.len() == bytes.len(), None => false,}
{
    if bytes.len() == 0 { return None; }
    let mut data: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut data, bytes.len());
    assert ok;
    vec_extend_from_slice(&mut data, &bytes);
    let mut words: Vec<usize> = vec_new();
    let ready = vec_try_reserve(&mut words, 2);
    assert ready;
    vec_push(&mut words, 5);
    vec_push(&mut words, 9);
    Some(Buffer { data: data, words: words })
}
fn pass(bytes: &[u8]) -> Option<Buffer> uses alloc {
    let owned: Option<Buffer> = build(&bytes);
    match owned {
        Some(value) => { return Some(value); }
        None => { return None; }
    }
}
fn relay(bytes: &[u8]) -> Option<Buffer> uses alloc {
    let b: Buffer = pass(&bytes)?;
    Some(b)
}
fn direct() -> Option<Buffer> uses alloc {
    let named = build(b"two");
    named
}
fn check_span(a: &[u8], b: &[usize]) -> bool {
    a.len() == 2 && b.len() == 1 && a[0] == 119 && b[0] == 9
}
struct Test { fixed: [u8; 2], data: Vec<u8>, ids: Vec<u64> }
fn span64(v: &[u64]) -> bool { v.len() == 2 && v[1] == 6 }
fn extend(r: &mut Test, suffix: &[u8]) uses alloc
    ensures r.fixed == old(r).fixed
    ensures r.data@ == old(r).data@.concat(suffix@)
{
    let room = vec_try_reserve(&mut r.data, suffix.len());
    assert room;
    vec_extend_from_slice(&mut r.data, &suffix);
}
fn snapshot() uses alloc {
    let mut row = Test { fixed: [2, 4], data: vec_new(), ids: vec_new() };
    let room = vec_try_reserve(&mut row.ids, 3);
    assert room;
    vec_push(&mut row.ids, 4);
    vec_push(&mut row.ids, 5);
    vec_push(&mut row.ids, 6);
    assert span64(&row.ids[1..3]);
    extend(&mut row, b"a");
    extend(&mut row, b"bcdefghijklmnopqrstuvwxyz");
    assert row.data.len() == 26 && row.data[25] == 122;
}
fn main() uses alloc {
    snapshot();
    let ok = direct();
    match ok {
        Some(item) => {
            assert item.data.len() == 3;
            assert item.data[0] == 116;
            assert check_span(&item.data[1..3], &item.words[1..2]);
        }
        None => { assert false; }
    }
    let forwarded = relay(b"yes");
    match forwarded {
        Some(y) => { assert y.data[0] == 121; }
        None => { assert false; }
    }
    let missing = relay(b"");
    match missing {
        Some(_) => { assert false; }
        None => { assert true; }
    }
}

MKT
for compiler in "$regular" "$checked"; do
    build "$tmp/demo"
    "$tmp/program"
    trap_case 's/item.data\[1\.\.3\]/item.data[1..4]/'
    trap_case 's/item.words\[1\.\.2\]/item.words[2..1]/'
    trap_case 's/ids\[1\.\.3\]/ids[1..4]/'
done
compiler=$checked
trap_case 's/b.data.len() == bytes.len()/b.data.len() < bytes.len()/'
trap_case 's/r.fixed == old(r).fixed/r.fixed != old(r).fixed/'
trap_case 's/concat(suffix@)/concat(suffix@).push(0u8)/'
reject 's/let ok = direct();/let ok = direct(); let alias = ok;/'
reject 's/let ok = direct();/let mut ok = direct(); ok = direct();/'
reject 's/let ok = direct();/let ok = direct(); let alias: Option<Buffer> = ok;/'
reject 's/let named = build(b"two");/let named = build(b"two"); let copy = named;/'
reject 's/let ok = direct();/let ok: Option<usize> = direct();/'
reject 's/let b: Buffer = pass/let b: usize = pass/'
reject 's/Some(b)$/Some(bytes)/'
reject 's/Some(value) => { return Some(value); }/Some(value) => { let copied: Buffer = value; return Some(value); }/'
reject 's/Some(value) => { return Some(value); }/Some(value) => { vec_push(\&mut value.data, 1); return Some(value); }/'
reject 's/None => { return None; }/None => { return Some(value); }/'
reject 's/match ok {/match direct() {/'
reject 's/Some(item) => {/Some(item) => { let x: Vec<u8> = item.data;/'
reject 's/Some(item) => {/Some(item) => { let x: \&[u8] = \&item.data[1..3];/'
reject 's/Some(item) => {/Some(item) => { let x: \&[usize] = \&item.words[1..2];/'
reject 's/Some(item) => {/Some(item) => { item.words[0] = 9;/'
reject 's/Some(item) => {/Some(item) => { item.data[0] = 9;/'
reject 's/Some(item) => {/Some(item) => { let x = item.data@;/'
reject 's/\&item.data\[1\.\.3\]/\&mut item.data[1..3]/'
reject 's/\&item.data\[1\.\.3\]/\&item.unknown[1..3]/'
reject 's/\&item.data\[1\.\.3\]/\&item.words[1..2]/'
reject 's/\&item.words\[1\.\.2\]/\&item.data[1..2]/'
reject 's/\&item.words\[1\.\.2\]/\&item.words[1..true]/'
reject 's/ids\[1\.\.3\]/ids[1..2u64]/'
reject 's/fn main() uses alloc/fn main()/'
reject 's/fn direct() -> Option<Buffer> uses alloc/fn direct() -> Option<Buffer>/'
reject 's/fn pass(bytes:/fn pass(unused: Option<Buffer>, bytes:/;s/pass(\&bytes)/pass(direct(), \&bytes)/'
reject 's/struct Buffer/#[derive(Copy)] struct Buffer/'
reject 's/data: data, words: words/data: data, words: data/'
reject 's/old(r).fixed/old(r).missing/'
reject 's/old(r).fixed/old(r).ids@/'
reject 's/old(r).data@/old(r).data/'
reject 's/old(r).data@/old(r).fixed@/'
reject 's/old(r).data@/old(r).unknown@/'
reject 's/old(r).data@/old(r).data@.concat(0u8)/'
reject 's/fn main()/struct Holder { value: Option<Buffer> } fn main()/'
reject 's/fn main()/#[derive(Copy)] struct Holder { value: Option<Buffer> } fn main()/'
reject 's/fn main()/fn consume(v: Option<Buffer>) {} fn main()/'
reject 's/fn main()/fn wrong() -> Option<Buffer> { None } fn main()/'
cat > "$tmp/demo" <<'MKT'
mod rows;
fn main() uses alloc {
    let result_owner: Option<rows::Row> = rows::make();
    match result_owner {
        Some(row) => { assert row.data.len() == 1 && row.data[0] == 7; }
        None => { assert false; }
    }
    let mut low: [u8; 1] = [0];
    let mut high: [u8; 1] = [0];
    rows::rotate(b"ab", &mut low, &mut high);
    assert low[0] == 98 && high[0] == 97;
}
#file rows
pub fn make() -> Option<Row> {
    let mut data: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut data, 1);
    if !ok { return None; }
    vec_push(&mut data, 7);
    Some(Row { data: data })
}
pub fn rotate(src: &[u8], lo: &mut [u8], hi: &mut [u8]) {
    lo[0] = src[1];
    hi[0] = src[0];
}
#spec rows
pub struct Row { pub data: Vec<u8> }
pub fn make() -> Option<Row>
    uses alloc
    ensures match result { Some(r) => r.data.len() == 1, None => true, };
example make() admits None;
example make() admits Some(Row { data: [7] });
example make() forbids Some(Row { data: [] });
pub fn rotate(src: &[u8], lo: &mut [u8], hi: &mut [u8])
    requires src.len() == 2 && lo.len() == 1 && hi.len() == 1
    ensures lo[0] == src[1] && hi[0] == src[0];
example rotate(b"ab", [0] => [98], [0] => [97]);
example rotate(b"ab", [0] => [98], [0] => [99]) != ();
MKT
for compiler in "$regular" "$checked"; do
    build "$tmp/demo"
    "$tmp/program"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq 5 ] || fail "runner coverage"
link -DMAKOTO_TEST
"$tmp/program"
reject 's/rows::Row/rows::Missing/'
reject 's/rows::Row/Row/'
reject 's/\&mut low, \&mut high/\&mut low, \&mut low/'
reject 's/\&mut low, \&mut high/\&low, \&mut high/'
reject 's/rows::rotate(b"ab"/rows::rotate(\&low/'

proposal() {
    sed "$1" "$tmp/demo" > "$tmp/bad"
    if cmp -s "$tmp/demo" "$tmp/bad"; then fail "missing $1"; fi
    rc=0
    "$checked" < "$tmp/bad" > "$tmp/program.c" 2> "$tmp/error" || rc=$?
    if [ "$2" = reject ]; then
        [ "$rc" -eq 1 ] || fail "proposal accepted $1"
        refused=$((refused + 1))
        return
    fi
    [ "$rc" -eq 0 ] || fail "bad proposal $1"
    link -DMAKOTO_TEST
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 101 ] || fail "bad proposal accepted $1"
    traps=$((traps + 1))
}
proposal 's/data: \[7\]/data: [8u32]/' reject
proposal 's/data: \[7\]/missing: [7]/' reject
proposal 's/Some(Row { data: \[7\]/Some(Other { data: [7]/' reject
proposal 's/\[0\] => \[98\]/[0] => [98,99]/' reject
proposal 's/\[0\] => \[98\]/[0] => [true]/' reject
proposal 's/\[0\] => \[98\]/[0]/' reject
proposal 's/forbids Some/admits Some/' trap
proposal 's/admits None/forbids None/' trap
proposal 's/\[0\] => \[97\]/[0] => [96]/' trap
proposal 's/\[0\] => \[99\]/[0] => [97]/' trap
echo "Optional records passed $traps runtime traps and $refused refusals."

