#!/bin/sh
# A mutable vector loan can receive a new scalar record.
# Existing owners permit replacement by fresh rows of the exact type.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-mutable-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Mutable scalar rows failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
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
    [ "$rc" = 101 ] || fail "status $rc for $1"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "runtime diagnostic $1"
}
cat > "$tmp/source" <<'MKT'
struct Span { start: usize, end: usize }
struct Book { entries: Vec<Span> }
fn add(out: &mut Vec<Span>, a: usize, b: usize) -> Option<()> uses alloc {
    let room = vec_try_reserve(&mut out, 1);
    if !room { return None; }
    vec_push(&mut out, Span { start: a, end: b });
    Some(())
}
fn edit(book: &mut Book, i: usize, n: usize) {
    book.entries[i] = Span { start: n, end: n + 1 };
}
fn first(book: &Book, i: usize) -> usize {
    book.entries[i].start
}
fn prepare(i: usize) -> Option<Book> uses alloc {
    let mut entries: Vec<Span> = vec_new();
    add(&mut entries, 1, 2)?;
    add(&mut entries, 3, 4)?;
    entries[i] = Span { start: 12, end: 13 };
    Some(Book { entries: entries })
}
fn run() -> Option<bool> uses alloc {
    let mut current = prepare(0)?;
    if first(&current, 0) != 12 || first(&current, 1) != 3 { return Some(false); }
    edit(&mut current, 1, 300);
    Some(first(&current, 1) == 300)
}
fn main() uses alloc {
    let ok = match run() { Some(x) => x, None => false, };
    assert ok;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/out: \&mut Vec<Span>/out: \&Vec<Span>/'
    reject 's/add(\&mut entries/add(\&entries/'
    reject 's/let mut entries/let entries/'
    reject 's/entries\[i\] =/entries[true] =/'
    reject 's/entries\[i\] =/entries[i] +=/'
    reject 's/Span { start: n, end: n + 1 }/Span { start: n }/'
    reject 's/Span { start: n, end: n + 1 }/Span { start: false, end: n + 1 }/'
    reject 's/Span { start: 12, end: 13 }/entries[1]/'
    reject 's/book: \&mut Book/book: \&Book/'
    trap_bad 's/prepare(0)/prepare(2)/'
    trap_bad 's/edit(\&mut current, 1/edit(\&mut current, 2/'
done
printf 'Mutable scalar vector loans and fresh replacement controls passed.\n'
