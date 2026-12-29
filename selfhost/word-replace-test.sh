#!/bin/sh
# The pinned Tokio wait queue stores four u64 values per task.
set -eu
regular=${1:?compiler}
checked=${2:?checked compiler}
catalog=${3:?pinned library catalog}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-waiters.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Word replacement failed ($1)" >&2; exit 1; }
build() {
    "$compiler" < "$1" > "$tmp/program.c" || fail "$1"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/program.c" -o "$tmp/program"
}
reject() {
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
    [ "$rc" = 1 ] || fail "$1"
}
trap_check() {
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || rc=$?
    [ "$rc" = 101 ] || fail "$1"
}
cat > "$tmp/owners" <<'MKT'
struct List { data: Vec<u64> }
fn fresh() -> List {
    let data: Vec<u64> = vec_new();
    List { data: data }
}
fn swap(list: &mut List, x: u64) -> u64 uses alloc
    requires list.data.len() == 1
    ensures result == old(list).data[0]
    ensures list.data.len() == 1 && list.data[0] == x
{
    let mut donor: Vec<u64> = vec_new();
    let ok = vec_try_reserve(&mut donor, 1);
    assert ok;
    vec_push(&mut donor, x);
    let previous: Vec<u64> = mem_replace(&mut list.data, donor);
    previous[0]
}
fn reset(q: &mut List, empty: bool) -> bool uses alloc
    ensures empty ==> q.data.len() == 0
    ensures !empty ==> q.data.len() == 2
{
    let mut words: Vec<u64> = vec_new();
    if empty {
        q.data = words;
        return true;
    }
    let ok = vec_try_reserve(&mut words, 2);
    assert ok;
    vec_push(&mut words, 17);
    vec_push(&mut words, 23);
    q.data = words;
    false
}
fn main() uses alloc {
    let mut q: List = fresh();
    let ok = vec_try_reserve(&mut q.data, 1);
    assert ok;
    vec_push(&mut q.data, 11);
    let old_value = swap(&mut q, u64::MAX);
    assert old_value == 11;
    assert q.data[0] == u64::MAX;
    let a = reset(&mut q, false);
    assert !a && q.data[1] == 23;
    let b = reset(&mut q, true);
    assert b && q.data.len() == 0;
}
MKT
cat > "$tmp/refusals" <<'MKT'
fn mem_replace() {} fn main() {}
fn main() { let mut words: Vec<u64> = vec_new(); }
fn main() { let words: Vec<usize> = vec_new(); }
fn no_alloc(q: &mut List) { let donor: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.data, donor); } fn main() {}
fn f(q: &List) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.data, d); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&q.data, d); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.bad, d); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.data[0], d); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.data, d, 1); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<usize> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.data, d); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<usize> = mem_replace(&mut q.data, d); } fn main() {}
fn f(q: &mut List) uses alloc { let old: Vec<u64> = mem_replace(&mut q.data, q.data); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.data, d); let n = d.len(); } fn main() {}
fn f(q: &mut List) uses alloc { let mut d: Vec<u64> = vec_new(); let old: Vec<u64> = mem_replace(&mut q.data, d); vec_push(&mut d, 0); } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); while false decreases 1 { let old: Vec<u64> = mem_replace(&mut q.data, d); } } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); while false decreases 1 { q.data = d; } } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); q.data = d; assert d.len() == 0; } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); if true { q.data = d; } q.data = d; } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<u64> = vec_new(); q.data = d; q.data = d; } fn main() {}
fn f(q: &mut List) uses alloc { let d: Vec<usize> = vec_new(); q.data = d; } fn main() {}
fn f(q: &List) uses alloc { let d: Vec<u64> = vec_new(); q.data = d; } fn main() {}
fn f(q: &mut List) uses alloc { q.data = q.data; } fn main() {}
fn f(q: &mut List) -> Vec<u64> uses alloc { let d: Vec<u64> = vec_new(); q.data = d; return d; } fn main() {}
fn f(q: &mut List, d: &mut Vec<u64>) uses alloc { q.data = d; } fn main() {}
MKT
{
    cat <<'MKT'
mod wait;
mod deadline;
mod tls_names;
mod rq_error;
use rq_error::Kind;
use wait::Waiters;
use wait::Wake;
fn main() uses alloc {
    let problem = rq_error::host_failure(1, -61, false, false, false);
    assert problem.kind == Kind::Connect;
    let invalid = rq_error::codec_failure(Kind::Protocol, 5, -25, true);
    assert invalid.kind == Kind::Protocol && invalid.sent;
    let later = deadline::after(18446744073709551611u64, 8u64);
    assert later == u64::MAX;
    assert deadline::remaining(9, 4) == 5;
    assert deadline::connect_timeout(300, 10) == 290;
    assert tls_names::host_kind(b"1.2.3.4") == 2;
    assert tls_names::dns_id_matches(b"*.a.b", b"x.a.b");
    assert !tls_names::dns_id_matches(b"*.a.b", b"x.y.a.b");
    let mut q: Waiters = Waiters::empty();
    assert q.count() == 0;
    let a: Option<u64> = q.enqueue(5, 3);
    let b: Option<u64> = q.enqueue(9, 1);
    assert a == Some(0u64);
    assert b == Some(1u64);
    assert q.any_waiting();
    let grant: u64 = q.grant(2);
    assert grant == 0;
    let next: Wake = q.next_to_wake(true);
    assert next.ok && next.task == 5;
    assert q.state(0) == 3;
    let first: u64 = q.leave(0);
    assert first == 3;
    let more: u64 = q.grant(1);
    assert more == 1;
    let wake: Wake = q.next_to_wake(false);
    assert wake.ok && wake.task == 9;
    assert q.state(1) == 2;
    assert !q.any_waiting();
    let last: u64 = q.leave(1);
    assert last == 2;
    assert q.state(1) == 4;
    assert q.count() == 0;
}
MKT
    for module in wait deadline tls_names; do
        printf '\n#file %s\n' "$module"
        cat "$catalog/tokio/src/$module.mkt"
    done
    printf '\n#file rq_error\n'
    cat "$catalog/reqwest/src/rq_error.mkt"
    for module in wait deadline tls_names; do
        printf '\n#spec %s\n' "$module"
        cat "$catalog/tokio/src/$module.spec.mkt"
    done
    printf '\n#spec rq_error\n'
    cat "$catalog/reqwest/src/rq_error.spec.mkt"
} > "$tmp/wait"
# Two returned model records must retain distinct word lists through
# the equality check even when their calls reuse the same stack frame.
cat > "$tmp/models" <<'MKT'
mod check_model;
fn main() uses alloc {
    let a = check_model::sample();
    assert a.words.len() == 2;
    assert a.words[1] == 22;
}
#file check_model
pub fn sample() -> Batch {
    let mut words: Vec<u64> = vec_new();
    let ok = vec_try_reserve(&mut words, 2);
    assert ok;
    vec_push(&mut words, 11u64);
    vec_push(&mut words, 22u64);
    Batch { words: words }
}
#spec check_model
pub struct Batch { pub words: Vec<u64> }
spec fn expected() -> Batch {
    Batch { words: [11, 22] }
}
spec fn different() -> Batch {
    Batch { words: [11, 23] }
}
spec fn empty() -> Batch {
    Batch { words: [] }
}
pub fn sample() -> Batch uses alloc
    ensures expected() != different()
    ensures result != empty()
    ensures result == expected();
example sample() admits Batch { words: [11, 22] };
example sample() forbids Batch { words: [11, 23] };
MKT
for compiler in "$regular" "$checked"; do
    build "$tmp/owners"
    "$tmp/program"
    build "$tmp/models"
    "$tmp/program"
    if [ "$compiler" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq 2 ] || fail 'model proposals'
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/program.c" -o "$tmp/program"
    "$tmp/program"
    build "$tmp/wait"
    "$tmp/program"
    "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/program.c" -o "$tmp/program"
    actual=$("$tmp/program") || fail 'library examples'
    [ "$actual" = '210020011220' ] || fail 'arrival order'
    while IFS= read -r line; do
        printf '%s\n' 'struct List { data: Vec<u64> }' "$line" > "$tmp/bad"
        reject "$line"
    done < "$tmp/refusals"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq 54 ] || fail 'missing proposals'
compiler=$checked
sed 's/words: \[11, 23\]/words: [11, 22]/' "$tmp/models" > "$tmp/bad"
build "$tmp/bad"
trap_check 'model word lists'
sed 's/old(list).data\[0\]/old(list).data[0] + 1/' "$tmp/owners" > "$tmp/bad"
build "$tmp/bad"
trap_check 'prior value'
sed 's/words: \[3, 9, 1, 0\]/words: [3usize, 9, 1, 0]/' "$tmp/wait" > "$tmp/bad"
reject 'example word type'
sed 's/admits Some(3)/admits Some(4)/' "$tmp/wait" > "$tmp/bad"
build "$tmp/bad"
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/program.c" -o "$tmp/program"
trap_check 'enqueue example'
echo 'Tokio wait, deadline, tls_names and reqwest rq_error passed 54 library examples, two model examples, 25 refusals and three checked traps.'
