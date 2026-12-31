#!/bin/sh
# Exercise an owned Vec<usize> together with the byte buffers owned by
# the pinned reqwest response. No connection or TLS service is involved.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-fields.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() { echo "Index vector field failed ($1)" >&2; exit 1; }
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
trap_case() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    if cmp -s "$tmp/$1" "$tmp/bad"; then fail "$2 absent"; fi
    build "$tmp/bad"
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" = 101 ] || fail "$2"
}
reject() {
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/program.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "$1"
}
{
    cat <<'MKT'
mod h1_bytes;
mod h1_fields;
mod rq_response;
use rq_response::Response;
use rq_response::header_value;
use rq_response::single_header_value;

fn reply() -> Response uses alloc
    ensures result.fields.len() == 8
    ensures result.fields[2] == 2
{
    let mut head: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut head, 8);
    assert ok;
    vec_extend_from_slice(&mut head, b"A:bcA:de");
    let mut fields: Vec<usize> = vec_new();
    let space = vec_try_reserve(&mut fields, 8);
    assert space;
    let spans: [usize; 8] = [0, 1, 2, 4, 4, 5, 6, 8];
    vec_extend_from_slice(&mut fields, &spans);
    let url: Vec<u8> = vec_new();
    Response { status: 204, minor: 1, head: head, head_len: 8, fields: fields,
        field_count: 2, body_len: 0, redirects: 0, reused: false, url: url }
}
fn main() uses alloc {
    let r = reply();
    assert rq_response::is_success(r.status);
    let mut dest: [u8; 2] = [0, 0];
    let ok = header_value(&r.head, &r.fields, r.field_count, b"a", &mut dest);
    assert ok == 2 && dest[0] == 98 && dest[1] == 99;
    let unique = single_header_value(&r.head, &r.fields, 1, b"a", &mut dest);
    assert unique == 2 && dest[0] == 98;
    let repeated = single_header_value(&r.head, &r.fields, 2, b"a", &mut dest);
    assert repeated == -3 && dest[0] == 98 && dest[1] == 99;
    let missing = header_value(&r.head, &r.fields, 2, b"b", &mut dest);
    assert missing == -1 && dest[0] == 98;
    let mut tiny: [u8; 1] = [27];
    let small = header_value(&r.head, &r.fields, 2, b"a", &mut tiny);
    assert small == -2 && tiny[0] == 27;
}
MKT
    for kind in file spec; do
        suffix=.mkt
        if [ "$kind" = spec ]; then suffix=.spec.mkt; fi
        for name in h1_bytes h1_fields rq_response; do
            package=http1
            if [ "$name" = rq_response ]; then package=reqwest; fi
            printf '\n#%s %s\n' "$kind" "$name"
            cat "$catalog/$package/src/$name$suffix"
        done
    done
} > "$tmp/response"

cat > "$tmp/source" <<'MKT'
mod offsets;
use offsets::Offsets;

fn bump(slice: &mut [usize]) { slice[0] += 1usize; }
fn push(data: &mut Vec<usize>, value: usize) uses alloc {
    vec_push(&mut data, value);
}
fn edit(a: &mut Offsets) uses alloc
    requires a.items.len() == 2
    ensures a.items.len() == old(a).items.len() + 1
    ensures a.items[0] == old(a).items[0] + 2
{
    let ok = vec_try_reserve(&mut a.items, 40);
    assert ok;
    push(&mut a.items, usize::MAX);
    bump(&mut a.items);
    a.items[0] += 1;
}
fn replace(a: &mut Offsets) -> usize uses alloc
    requires a.items.len() == 2
    ensures result == old(a).items[0]
    ensures a.items.len() == 1 && a.items[0] == 7
{
    let mut donor: Vec<usize> = vec_new();
    let ok = vec_try_reserve(&mut donor, 1);
    assert ok;
    vec_push(&mut donor, 7usize);
    let previous: Vec<usize> = mem_replace(&mut a.items, donor);
    previous[0]
}
fn clear(a: &mut Offsets) uses alloc {
    let empty: Vec<usize> = vec_new();
    a.items = empty;
}
fn main() uses alloc {
    let mut a = offsets::start();
    let b = offsets::start();
    assert a == b;
    edit(&mut a);
    assert a != b && b.items[0] == 2;
    let n = a.items.len();
    assert n == 3 && vec_capacity(&a.items) >= n;
    let i = a.items[0];
    assert i == 4usize;
    let x = vec_remove(&mut a.items, 2);
    assert x == usize::MAX;
    let old_first = replace(&mut a);
    assert old_first == 4;
    clear(&mut a);
    assert a.items.len() == 0;
}
#file offsets
pub fn start() -> Offsets {
    let mut data: Vec<usize> = vec_new();
    let ok = vec_try_reserve(&mut data, 2);
    assert ok;
    vec_push(&mut data, 2);
    vec_push(&mut data, 5);
    Offsets { items: data }
}
#spec offsets
pub struct Offsets { pub items: Vec<usize> }
spec fn initial() -> Offsets { Offsets { items: [2,5] } }
spec fn other() -> Offsets { Offsets { items: [2,6] } }
pub fn start() -> Offsets uses alloc
    ensures initial() != other()
    ensures result == initial();
example start() admits Offsets { items: [2,5] };
example start() forbids Offsets { items: [2,6] };
MKT
cat > "$tmp/refusals" <<'MKT'
#[derive(Copy)] struct Bad { x:Vec<usize> }
struct Bad { x:&mut Vec<usize> }
fn f(a:&C) uses alloc { vec_push(&mut a.v,4); }
fn f(a:&C) { a.v[0]=4; }
fn f(a:&mut C) { a.v[0]=4u64; }
fn f(a:&mut C) uses alloc { vec_push(&mut a.v,4u64); }
fn f(a:&mut C) uses alloc { vec_extend_from_slice(&mut a.v,&a.v); }
fn f(a:&mut C) uses alloc { vec_push(&mut a.v,a.v[0]); }
fn f(a:&mut C) uses alloc { let x:Vec<usize> = a.v; }
fn f(a:&mut C) -> Vec<usize> uses alloc { a.v }
fn f(a:&mut C) uses alloc { a.v=vec_new(); }
fn g(v:&mut Vec<u64>){} fn f(a:&mut C) { g(&mut a.v); }
fn g(v:&[u64]){} fn f(a:&mut C) { g(&a.v); }
fn g(v:&mut [u64]){} fn f(a:&mut C) { g(&mut a.v); }
fn g(v:&mut Vec<usize>){} fn f(a:&mut C) { g(&mut a.bad); }
fn g(v:&mut Vec<usize>){} fn f(a:&mut C) { g(&mut a.v[0]); }
fn f() -> C uses alloc { let v: Vec<u64> = vec_new(); C { v:v } }
struct Pair { a:Vec<usize>, b:Vec<usize> } fn f()->Pair uses alloc { let v:Vec<usize> = vec_new(); Pair { a:v, b:v } }
fn f() uses alloc { let v:Vec<usize> = vec_new(); let c=C {v:v}; let x=v.len(); }
fn f(a:&mut C) { let x:u64=vec_remove(&mut a.v,0); }
fn f(a:&mut C) uses alloc { let d: Vec<u64> = vec_new(); a.v=d; }
fn f(a:&mut C) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<usize> = mem_replace(&mut a.v,d); }
fn f(a:&mut C) uses alloc { let d: Vec<usize> = vec_new(); let old: Vec<u64> = mem_replace(&mut a.v,d); }
fn f(a:&mut C) uses alloc { let d: Vec<usize> = vec_new(); let old: Vec<usize> = mem_replace(&mut a.v,d); let n = d.len(); }
fn f(a:&mut C) uses alloc { let d: Vec<usize> = vec_new(); a.v=d; let n = d.len(); }
fn f(a:&mut C) { vec_push(&mut a.v,4); }
MKT
for compiler in "$regular" "$checked"; do
    for case_name in response source; do
        build "$tmp/$case_name"
        "$tmp/program"
        if [ "$compiler" = "$checked" ]; then
            count=2
            if [ "$case_name" = response ]; then count=46; fi
            [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = "$count" ] || fail 'missing proposals'
        fi
        link -DMAKOTO_TEST
        "$tmp/program"
    done
    trap_case source 's/let i = a.items\[0\]/let i = a.items[3]/'
    trap_case source 's/a.items\[0\] += 1/a.items[3] += 1/'
    trap_case source 's/let x = vec_remove(\&mut a.items, 2)/let x = vec_remove(\&mut a.items, 3)/'
    while IFS= read -r line; do
        printf '%s\n' 'struct C { v:Vec<usize> }' "$line" 'fn main(){}' > "$tmp/bad"
        reject "$line"
    done < "$tmp/refusals"
done
compiler=$checked
trap_case source 's/old(a).items\[0\] + 2/old(a).items[0] + 1/'
trap_case source 's/old(a).items.len() + 1/old(a).items.len() + 2/'
trap_case source 's/result == old(a).items\[0\]/result == old(a).items[0] + 1/'
trap_case source 's/items: \[2,6\]/items: [2,5]/'
sed 's/items: \[2,5\]/items: [2u64,5]/' "$tmp/source" > "$tmp/bad"
reject 'model index type'
echo 'Vec<usize> fields passed 46 HTTP and response proposals, 2 model proposals, 7 traps and 27 refusals.'
