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
echo 'Inferred byte-buffer length and element type, rejecting seven invalid projections and trapping an out-of-range read.'
