#!/bin/sh
# Transfer a fresh payload with two buffers through one successful arm.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fresh-owned.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
struct Report { data: Vec<u8>, codes: Vec<usize> }
struct Other { data: Vec<u8>, codes: Vec<usize> }
fn make(line: &[u8]) -> Option<Report> uses io, alloc {
    print_uint(line.len() as u64);
    if line.len() == 0 { return None; }
    let mut data: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut data,line.len());
    assert ok;
    vec_extend_from_slice(&mut data,&line);
    let mut codes: Vec<usize> = vec_new();
    let room = vec_try_reserve(&mut codes,1);
    assert room;
    vec_push(&mut codes,line.len());
    Some(Report { data:data, codes:codes })
}
fn read(line: &[u8]) -> usize uses io, alloc {
    let row = match make(&line) {
        Some(report) => report,
        None => { return 0; },
    };
    if row.data[0] == 120 { return row.codes[0]; }
    row.data.len()+1
}
fn main() uses io, alloc {
    let first = read(b"xyz");
    let second = read(b"");
    let last = read(b"q");
    assert first == 3 && second == 0 && last == 2;
}
MKT
change() {
    sed "$1" "$tmp/input" > "$tmp/edited"
    if cmp -s "$tmp/input" "$tmp/edited"; then exit 1; fi
}
build() {
    "$compiler" < "$1" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/test"
}
for compiler do
    build "$tmp/input"
    "$tmp/test" > "$tmp/out"
    printf 301 > "$tmp/expected"
    cmp "$tmp/out" "$tmp/expected"
    for edit in 's/let row = match/let row: Other = match/' \
        's/match make(\&line)/match make(false)/' \
        's/Some(report) => report/Some(_) => report/' \
        's/Some(report) => report/Some(report) => other/' \
        's/Some(report) => report/Some(report) => report.data/' \
        's/Some(report) => report/Some(report) => \&report/' \
        's/Some(report) => report/Some(report) => { return 1; }/' \
        's/Some(report) => report/Some(report) => report, Some(v) => v/' \
        's/None => { return 0; }/None => report/' \
        's/None => { return 0; }/None => { assert true; }/' \
        's/None => { return 0; }/None => { return false; }/' \
        's/if row.data/let copy = row; if row.data/' \
        's/if row.data/if report.data/' \
        's/-> usize uses io, alloc/-> usize uses io/'; do
        change "$edit"
        rc=0
        "$compiler" < "$tmp/edited" > "$tmp/code.c" 2> "$tmp/err" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$tmp/code.c"; then
            echo "Unexpected translation status for $edit ($rc)" >&2
            exit 1
        fi
    done
    for edit in 's/row.codes\[0\]/row.codes[1]/' 's/return 0;/return 1;/'; do
        change "$edit"
        build "$tmp/edited"
        rc=0
        "$tmp/test" >"$tmp/out" 2>"$tmp/err" || rc=$?
        test "$rc" = 101
        grep -qx 'Makoto runtime check failed' "$tmp/err"
    done
done
echo 'Fresh owned options passed three calls, fourteen refusals and two traps.'
