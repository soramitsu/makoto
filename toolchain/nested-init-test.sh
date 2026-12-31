#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-init.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Nested initializer check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
#[derive(Copy)]
struct Span { lo: usize, hi: usize }
#[derive(Copy)]
struct Header { entry: Span, count: usize }
struct Settings { header: Header, ok: bool }
fn entries(n: u8) -> Option<Span> {
    if n == 0 { return None; }
    Some(Span { lo:1, hi:n as usize })
}
fn decode(x: Option<u8>) -> Option<usize> {
    let selected = match x {
        Some(size) => match entries(size) {
            Some(v) => v,
            None => { return None; }
        },
        None => Span { lo:0, hi:0 },
    };
    let header = Header { entry:selected, count:2 };
    let mut settings = Settings { header:header, ok:true };
    settings.header.entry.hi += 1;
    Some(settings.header.entry.hi - settings.header.entry.lo)
}
fn main() {
    assert decode(Some(7)) == Some(7);
    assert decode(Some(0)) == None;
    assert decode(None) == Some(1);
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/let selected =/let selected: usize =/'
reject 's/Some(v) => v,/Some(v) => size,/'
reject 's/Some(v) => v,/Some(v) => {},/'
reject 's/Some(v) => v,/Some(v) => v.lo,/'
reject 's/None => Span { lo:0, hi:0 }/None => v/'
reject 's/None => Span { lo:0, hi:0 }/None => size/'
reject 's/None => { return None; }/None => true,/'
reject 's/None => { return None; }/Some(v2) => v2,/'
reject 's/None => { return None; }//'
reject 's/let mut settings/let settings/'
reject 's/let header = Header/let copy = v; let header = Header/'
reject 's/settings.header.entry.hi += 1;/let duplicate = settings;/'
reject 's/settings.header.entry.hi += 1;/settings.header.entry.nope = 1;/'
reject 's/struct Settings {/#[derive(Copy)] struct Container { inner: Settings } struct Settings {/'
printf 'Nested match initializers and nested Copy fields in a local owner passed.\n'
