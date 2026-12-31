#!/bin/sh
# A notification arriving before the wait must survive, even if the
# worker has exited by the time the waiting thread reaches park.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-permit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'MKT'
use std::task;
fn wake(parent: u64) -> u64 uses thread {
    let me: u64 = task_current();
    assert me != parent;
    task_unpark(parent);
    return me;
}
fn block() -> u64 uses thread {
    let ready: i64 = task_park(18446744073709551615);
    assert ready == 0;
    return 1;
}
fn verify(id: u64) uses thread {
    task_unpark(id);
    let first: i64 = task_park(0);
    assert first < 0;
}
fn main() uses thread, alloc, io {
    let parent: u64 = task_current();
    assert parent != 0;
    task_unpark(parent);
    task_unpark(parent);
    let once: i64 = task_park(0);
    assert once == 0;
    verify(0);
    match task::spawn(move || wake(parent)) {
        Ok(t) => {
            let done: u64 = block();
            let id: u64 = task_join(t);
            verify(id);
            print_uint(done);
        },
        Err(_) => { print_uint(0); }
    }
}
MKT
reject() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then exit 1; fi
    code=0
    "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/log" || code=$?
    if [ "$code" != 1 ]; then echo "missed refusal for $1" >&2; exit 1; fi
}
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -pthread "$@" "$tmp/test.c" -o "$tmp/test"
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/test.c"
    link
    n=0
    while [ "$n" -lt 20 ]; do
        [ "$("$tmp/test")" = 1 ]
        n=$((n+1))
    done
    reject 's/verify(id: u64) uses thread/verify(id: u64) uses io/'
    reject 's/block() -> u64 uses thread/block() -> u64/'
    reject 's/wake(parent: u64) -> u64 uses thread/wake(parent: u64) -> u64 uses alloc/'
    reject 's/task_current()/task_current(0)/'
    reject 's/task_unpark(id)/task_unpark()/'
    reject 's/task_unpark(id)/task_unpark(id, id)/'
    reject 's/task_unpark(id)/task_unpark(false)/'
    reject 's/task_park(0)/task_park()/'
    reject 's/task_park(0)/task_park(false)/'
    reject 's/task_park(0)/task_park(0, 0)/'
    reject 's/let once: i64/let once: u64/'
    reject 's/let parent: u64/let parent: i64/'
    reject 's/verify(0);/proof { assert task_current() == 1; }/'
    reject 's/verify(0);/proof { assert task_park(0) == 0; }/'
    reject 's/^fn wake/fn task_current() -> u64 { return 2; } fn wake/'
done
echo 'Parking passed 40 joined runs, early and duplicate permits, expired deadlines and 30 refusals.'

