#!/bin/sh
# A projection yields a scalar length or element. It must not duplicate
# the owner, and the inferred index still needs the ordinary bounds check.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-length.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
struct Sink { data: Vec<u8>, ok: bool }
fn check(out: &mut Sink) -> usize uses alloc {
    let start = out.data.len();
    if !vec_try_reserve(&mut out.data, 1) { return start; }
    vec_push(&mut out.data, 73);
    let byte = out.data[start];
    assert byte == 73;
    let end = out.data.len();
    assert end == start + 1;
    end
}
fn main() -> u8 uses alloc {
    let mut out = Sink { data: vec_new(), ok: true };
    if check(&mut out) != 1 { return 1; }
    if check(&mut out) != 2 { return 2; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/run"
}
for tool do
    build "$tmp/input"
    "$tmp/run"
    for edit in 's/let start = out.data.len();/let start = out.data.len(1);/' \
        's/out.data.len()/out.ok.len()/' \
        's/out.data.len()/out.data.length()/' \
        's/out.data.len()/out.unknown.len()/' \
        's/let start =/let start: u8 =/' \
        's/let byte =/let byte: usize =/' \
        's/let start =/let alias = out.data; let start =/'; do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/code.c" 2> "$tmp/err"; then
            echo "Invalid field projection accepted for $edit" >&2
            exit 1
        fi
    done
    sed 's/let byte = out.data\[start\]/let byte = out.data[start + 1]/' "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    if test "$code" != 101;then echo 'Missing field index bounds trap' >&2;exit 1;fi
done
cat > "$tmp/exchange" <<'MKT'
struct Sink { data: Vec<u8>, ok: bool }
fn empty() -> Sink uses alloc { Sink { data: vec_new(), ok: true } }
fn create_from(out: &Sink) -> Sink uses alloc { empty() }
fn drain(out: Sink) -> Option<Vec<u8>> uses alloc {
    if !out.ok { return None; }
    let mut w = out;
    let data = mem_replace(&mut w.data, vec_new());
    Some(data)
}
fn take(out: &mut Sink) -> Option<Vec<u8>> uses alloc {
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
for tool do
    build "$tmp/exchange"
    "$tmp/run"
    for edit in 's/mem_replace(\&mut out, empty())/mem_replace(\&out, empty())/' \
        's/mem_replace(\&mut out, empty())/mem_replace(\&mut out, create_from(\&out))/' \
        's/mem_replace(\&mut out, empty())/mem_replace(\&mut out, vec_new())/' \
        's/mem_replace(\&mut out, empty())/mem_replace(\&mut out, empty(), empty())/' \
        's/take(out: \&mut Sink)/take(out: \&Sink)/'; do
        sed "$edit" "$tmp/exchange" > "$tmp/bad"
        if cmp -s "$tmp/exchange" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/code.c" 2> "$tmp/err"; then
            echo "Invalid replacement accepted for $edit" >&2
            exit 1
        fi
    done
done
echo 'Checked inferred byte-buffer length, element type and whole-record exchange with twelve refusals and a bounds trap.'
