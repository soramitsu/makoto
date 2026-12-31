#!/bin/sh
# A projected mutable slice is confined to the initialized vector prefix.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-vector-range.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Vector range failed ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
struct Frame { bytes: Vec<u8>, other: Vec<u8> }
fn receive(data: &mut [u8], tag: &[u8]) -> usize {
    if data.len() > 0 && tag.len() == 1 { data[0] = tag[0]; }
    data.len()
}
fn read(frame: &mut Frame, start: usize, end: usize) -> usize {
    receive(&mut frame.bytes[start..end], &frame.other)
}
fn main() uses alloc {
    let mut buf: Vec<u8> = vec_new();
    let mut tag: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut buf, 8);
    assert ok;
    let ready: bool = vec_try_reserve(&mut tag, 1);
    assert ready;
    vec_push(&mut buf, 9);
    vec_push(&mut buf, 8);
    vec_push(&mut buf, 7);
    vec_push(&mut tag, 42);
    let mut f: Frame = Frame { bytes: buf, other: tag };
    let n: usize = read(&mut f, 1, 2);
    assert n == 1;
    let empty: usize = read(&mut f, 3, 3);
    assert empty == 0 && f.bytes.len() == 3;
    assert f.bytes[0] == 9 && f.bytes[1] == 42 && f.bytes[2] == 7;
}
MKT
build() {
    "$compiler" < "$1" > "$tmp/generated.c"
    set --
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/generated.c" -o "$tmp/run"
}
edit() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then fail "missing edit $1"; fi
}
reject() {
    edit "$1"
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/output" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
for compiler in "$regular" "$checked"; do
    build "$tmp/input"
    "$tmp/run"
    for range in '3, 4' '2, 1'; do
        edit "s/f, 1, 2/f, $range/"
        # Removing the assertions isolates the bounds check.
        sed '/assert n == 1/,$d' "$tmp/bad" > "$tmp/trap"
        echo '}' >> "$tmp/trap"
        build "$tmp/trap"
        rc=0
        "$tmp/run" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 101 ] || fail "bounds $range"
        grep -q 'Makoto runtime check failed' "$tmp/error" || fail "unexpected trap"
    done
    reject 's/\&frame.other/\&frame.bytes/'
    reject 's/\&frame.other/\&frame.bytes[0..1]/'
    reject 's/\&mut frame.bytes/\&frame.bytes/'
    reject 's/\&mut Frame/\&Frame/'
    reject 's/\&mut \[u8\]/\&mut [u32]/'
    reject 's/start\.\.end/false..end/'
    reject 's/start\.\.end/start..true/'
done
echo "Mutable field ranges, two bounds checks and seven refusals passed."
