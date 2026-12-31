#!/bin/sh
# The buffer in the entry snapshot must outlive a record replacement,
# including a return that moves the previous allocation to its caller.
set -eu
tool=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-prior-buffer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/input" <<'MKT'
struct Sink { data: Vec<u8>, ok: bool }
fn empty() -> Sink uses alloc { Sink { data: vec_new(), ok: true } }
fn create_from(out: &Sink) -> Sink uses alloc { empty() }
fn drain(out: Sink) -> Option<Vec<u8>> uses alloc {
    if !out.ok { return None; }
    let mut w = out;
    let data = mem_replace(&mut w.data, vec_new());
    Some(data)
}
fn take(out: &mut Sink) -> Option<Vec<u8>> uses alloc
    ensures match result { Some(bytes) => old(out).ok && bytes@ == old(out).data@, None => !old(out).ok, }
{
    let prior = mem_replace(&mut out, empty());
    drain(prior)
}
fn main() -> u8 uses alloc {
    let mut out = empty();
    if !vec_try_reserve(&mut out.data, 1) { return 2; }
    vec_push(&mut out.data, 15);
    let first = take(&mut out);
    match first {
        Some(v) => { if v.len() != 1 || v[0] != 15 { return 3; } }
        None => { return 4; }
    }
    if !out.ok || out.data.len() != 0 { return 5; }
    out.ok = false;
    let second = take(&mut out);
    match second {
        Some(_) => { return 6; }
        None => {}
    }
    if !out.ok || out.data.len() != 0 { return 7; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/run"
}
build "$tmp/input"
"$tmp/run"
for edit in 's/old(out).data@/old(out).ok@/' \
    's/old(out).data@/old(out).missing@/' \
    's/old(out).data@/old(unknown).data@/' \
    's/old(out).data@/old(out, out).data@/' \
    's/old(out).data@/old(out).data/' \
    's/old(out).data@/old(out).data@@/'; do
    sed "$edit" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/code.c" 2> "$tmp/err";then
        echo "Invalid snapshot accepted for $edit" >&2; exit 1
    fi
done
for edit in 's/let prior =/if out.data.len() > 0 { out.data[0] = 32; } let prior =/' \
    's/bytes@ == old(out).data@/bytes@ == out.data@/'; do
    sed "$edit" "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    if test "$code" != 101;then echo "Missing snapshot trap for $edit" >&2;exit 1;fi
done
echo 'Checked the entry snapshot against a moved vector, six invalid projections and two false comparisons.'
