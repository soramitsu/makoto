#!/bin/sh
# Move a non-Copy inline record into a returned Some, after a guard
# or a fallible call. Neither case permits copying a still-live owner.
set -eu
normal=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-option.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Option record transfer failed (%s)\n' "$1" >&2; exit 1; }
cat > "$work/main.mkt" <<'MKT'
struct Span { start: usize, stop: usize }
struct Other { start: usize, stop: usize }
fn scan(n: usize) -> Option<Span> {
    if n == 0 { return None; }
    Some(Span { start: 1, stop: n })
}
fn filter(n: usize) -> Option<Span>
    ensures match result {
        Some(m) => m.start == 1 && m.stop == n && m.start < m.stop,
        None => true,
    }
{
    let item = scan(n)?;
    if item.start == item.stop { return None; }
    Some(item)
}
fn extend(n: usize) -> Option<Span> {
    let mut item: Span = Span { start: 1, stop: n };
    if n > 1 { return Some(item); }
    item.stop = 2;
    Some(item)
}
fn main() {
    let a = match filter(0) { Some(m) => m.stop, None => 0usize, };
    let b = match filter(1) { Some(m) => m.stop, None => 0usize, };
    let c = match filter(9) { Some(m) => m.stop, None => 0usize, };
    let d = match extend(0) { Some(m) => m.stop, None => 0usize, };
    let e = match extend(8) { Some(m) => m.stop, None => 0usize, };
    assert a == 0 && b == 0 && c == 9 && d == 2 && e == 8;
}
MKT
reject() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "missing mutation $1"; fi
    status=0
    "$tool" < "$work/bad.mkt" > "$work/out.c" 2> "$work/err" || status=$?
    [ "$status" = 1 ] && grep -q '^#error Makoto translation failed' "$work/out.c" || fail "$1"
}
for tool in "$normal" "$checked"; do
    "$tool" < "$work/main.mkt" > "$work/out.c"
    test "$(grep -c '\.some=1,\.value=take_record_[0-9]*(&v_item)' "$work/out.c")" -eq 3
    cc -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$work/out.c" -o "$work/out"
    "$work/out"
    sed 's/m.stop == n/m.stop > n/' "$work/main.mkt" > "$work/bad.mkt"
    "$tool" < "$work/bad.mkt" > "$work/out.c"
    cc -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$work/out.c" -o "$work/out"
    status=0
    "$work/out" > "$work/output" 2> "$work/err" || status=$?
    [ "$status" = 101 ] && grep -q '^Makoto runtime check failed' "$work/err" || fail 'false postcondition'
    reject 's/Some(item)/Some(\&item)/'
    reject 's/Some(item)/Some(item.stop)/'
    reject 's/Some(item)/Some(item, item)/'
    reject 's/Some(item)/Some(missing)/'
    reject 's/return Some(item);/let copy = item; return Some(item);/'
    reject 's/return Some(item);/ghost let image = item; return Some(image);/'
    reject 's/return Some(item);/let both: Option<Span> = Some(item); return Some(item);/'
    reject 's/let mut item: Span = Span/let mut item: Other = Other/'
    reject 's/fn main() {/fn bad(item: \&Span) -> Option<Span> { Some(item) } fn main() {/'
done
echo 'Returned non-Copy scalar records through Some and rejected duplicate, borrowed, malformed and mistyped payloads.'
