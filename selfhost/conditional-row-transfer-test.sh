#!/bin/sh
# Each iteration creates a fresh donor. A use in the other branch
# is valid. A use after a push, including after the join, is invalid.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-branch.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
cat > "$tmp/source" <<'MKT'
fn collect(add: bool) -> Option<usize> uses alloc {
    let mut rows: Vec<Vec<u8>> = vec_new();
    if !vec_try_reserve(&mut rows,2) { return None; }
    let mut total = 0usize;
    for i in 0usize..2usize {
        let mut row: Vec<u8> = vec_new();
        if !vec_try_reserve(&mut row,1) { return None; }
        vec_push(&mut row,5);
        if add {
            vec_push(&mut rows,row);
        } else {
            total = total + row.len() + 1;
        }
    }
    Some(total + rows.len())
}
fn main() -> u8 uses alloc {
    if collect(true) != Some(2) { return 1; }
    if collect(false) != Some(4) { return 2; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/run"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
}
reject() {
    mutate "$1"
    code=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || code=$?
    test "$code" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Expected rejection for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run"
    reject 's/rows,row);/rows,row);total += row.len();/'
    reject 's/rows,row);/rows,row);vec_push(\&mut rows,row);/'
    reject '/^            total = total/{n;s/}/} total += row.len();/;}'
    reject '/for i in 0usize/d;s/if add {/for i in 0usize..2usize { if add {/'
    reject 's/vec_push(\&mut rows,row)/vec_push(\&mut rows,\&row)/'
    reject 's/let mut rows/let rows/'
done
echo 'Conditional row transfers kept the alternative path live and rejected six invalid moves.'
