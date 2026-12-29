#!/bin/sh
# Shared rows borrow their buffers until the call returns.
set -eu
test "$#" -ge 1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-borrowed-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn count(bytes: &[u8]) -> usize {
    bytes.len()
}
fn size(parts: &[Vec<u8>], pos: usize) -> usize {
    count(&parts[pos])
}
fn forward(parts: &[Vec<u8>]) -> usize {
    if parts.len() == 0 { return 0; }
    size(&parts, parts.len() - 1)
}
fn main() uses io, alloc {
    let mut data: Vec<Vec<u8>> = vec_new();
    print_uint(forward(&data) as u64);
    let ready: bool = vec_try_reserve(&mut data, 2);
    if !ready { return; }
    let empty: Vec<u8> = vec_new();
    vec_push(&mut data, empty);
    let mut row: Vec<u8> = vec_new();
    let room: bool = vec_try_reserve(&mut row, 1);
    if !room { return; }
    vec_push(&mut row, 42);
    vec_push(&mut data, row);
    print_uint(size(&data, 0) as u64);
    print_uint(forward(&data) as u64);
    let removed: Vec<u8> = vec_remove(&mut data, 1);
    print_uint(removed[0] as u64);
    print_uint(forward(&data) as u64);
}
MKT
link() {
    "$compiler" < "$1" > "$tmp/main.c"
    cc -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -fsanitize=address,undefined -fno-sanitize-recover=all "$tmp/main.c" -o "$tmp/program"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/source"; then exit 1; fi
    rc=0
    "$compiler" < "$tmp/changed" > "$tmp/rejected.c" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ]; then
        echo "Wrong status $rc for $1" >&2
        exit 1
    fi
}
for compiler do
    link "$tmp/source"
    test "$("$tmp/program")" = 001420
    sed 's/size(&data, 0)/size(\&data, 2)/' "$tmp/source" > "$tmp/outside"
    link "$tmp/outside"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    test "$code" = 101
    reject 's/count(&parts\[pos\])/count(\&mut parts[pos])/'
    reject 's/count(&parts\[pos\])/count(parts[pos])/'
    reject 's/count(&parts\[pos\])/count(\&parts[false])/'
    reject 's/count(&parts\[pos\])/let owned: Vec<u8> = parts[pos]; owned.len()/'
    reject 's/count(&parts\[pos\])/let alias: \&[u8] = \&parts[pos]; count(\&alias)/'
    reject 's/let ready:/let saved: \&[Vec<u8>] = \&data; let ready:/'
    reject 's/size(&data, 0)/size(\&mut data, 0)/'
    reject 's/size(&data, 0)/size(data, 0)/'
    reject 's/size(&data, 0)/size(\&data, forward(\&mut data))/'
    reject 's/fn main()/fn escape(xs: \&[Vec<u8>]) -> \&[Vec<u8>] { \&xs } fn main()/'
done
echo 'Shared rows preserved owned data, checked bounds and refused ten invalid uses.'
