#!/bin/sh
# A vector of inline rows owns each copy, including after growth.
set -eu
test "$#" = 2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-push-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn main() uses alloc {
    let mut pairs: Vec<[usize;2]> = vec_new();
    let mut quads: Vec<[usize;4]> = vec_new();
    let mut last = [0usize;2];
    let mut row: [usize;4] = [5usize,6usize,7usize,8usize];
    for i in 0usize..3usize {
        if !vec_try_reserve(&mut pairs,1) { assert false; }
        if !vec_try_reserve(&mut quads,1) { assert false; }
        last = [i,i+1];
        vec_push(&mut pairs,last);
        vec_push(&mut quads,row);
        row[2] = 25;
    }
    let mut saved = pairs[1];
    let copy = quads[0];
    saved[0] = 90;
    quads[0][3] = 15;
    assert saved[0] == 90 && pairs[1][0] == 1;
    assert pairs[0][1] == 1 && pairs[2][1] == 3;
    assert quads[0][2] == 7 && quads[1][2] == 25;
    assert quads[0][3] == 15 && copy[3] == 8;
}
MKT
build() {
    "$tool" < "$1" > "$tmp/program.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/program"
}
change() {
    sed "$1" "$tmp/source" > "$tmp/edit"
    if cmp -s "$tmp/edit" "$tmp/source"; then exit 1; fi
}
for tool do
    build "$tmp/source"
    "$tmp/program"
    for edit in 's/pairs,last/pairs,row/' 's/quads,row/quads,last/' \
        's/pairs,last/pairs,\&last/' 's/quads,row/quads,\&mut row/' \
        's/pairs,last/pairs,last[1]/' 's/pairs,last/pairs,last,last/' \
        's/pairs,last/pairs,last + 1/' 's/let mut last =/let mut last: [u64;2] =/' \
        's/let mut saved =/let mut saved: [usize;3] =/' \
        's/let copy =/let copy: [usize;2] =/'; do
        change "$edit"
        rc=0
        "$tool" < "$tmp/edit" > "$tmp/program.c" 2> "$tmp/log" || rc=$?
        [ "$rc" = 1 ] && grep -q 'unsupported or invalid' "$tmp/log" || { echo "Accepted $edit" >&2; exit 1; }
    done
    for edit in 's/let mut saved = pairs\[1\]/let mut saved = pairs[3]/' \
        's/quads\[0\]\[3\] = 15/quads[0][4] = 15/' \
        's/quads\[0\]\[3\] = 15/quads[3][3] = 15/'; do
        change "$edit"
        build "$tmp/edit"
        rc=0
        "$tmp/program" > "$tmp/log" 2>&1 || rc=$?
        [ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || { echo "Missing trap for $edit" >&2; exit 1; }
    done
done
echo 'Two- and four-word row copies, ten refusals and three bounds traps passed in both modes.'
