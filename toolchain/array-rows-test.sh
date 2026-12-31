#!/bin/sh
# A row is live only after its fallible initializer has succeeded.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
ulimit -c 0
cat > "$tmp/input" <<'MKT'
fn row(key: u8, fail: u8) -> Option<Vec<u8>> uses alloc {
    if key == fail { return None; }
    let mut cell: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut cell, 1);
    if !room { return None; }
    vec_push(&mut cell, key);
    Some(cell)
}
fn first(s: &[u8]) -> u8 { if s.len() == 1 { return s[0]; } 0 }
fn last(items: &[Vec<u8>]) -> u8 {
    if items.len() == 0 { return 0; }
    let i = items.len() - 1;
    if items[i].len() != 1 { return 0; }
    return first(&items[i]);
}
fn rows(fail: u8) -> Option<u8> uses alloc {
    let outer = row(7, fail)?;
    let one = [row(1, fail)?];
    let two = [row(2, fail)?, row(3, fail)?];
    let three = [row(4, fail)?, row(5, fail)?, row(6, fail)?];
    if last(&one) != 1 || last(&two) != 3 || last(&three) != 6 { return None; }
    if outer[0] != 7 || three[1].len() != 1 { return None; }
    let value = first(&three[1]);
    Some(value)
}
fn main() -> u8 uses alloc {
    let mut i: u8 = 0;
    while i < 8
        decreases 8 - i
    {
        match rows(i) {
            Some(key) => { if i != 0 || key != 5 { return 1; } }
            None => { if i == 0 { return 2; } }
        }
        i += 1;
    }
    0
}
MKT
for tool do
    "$tool" < "$tmp/input" > "$tmp/code.c"
    flags=
    if [ "${SANITIZE:-0}" = 1 ]; then flags='-fsanitize=address,undefined -fno-sanitize-recover=all'; fi
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types $flags "$tmp/code.c" -o "$tmp/run"
    "$tmp/run"
    for change in 's/let two/let mut two/' \
        's/row(3, fail)?/row(3, fail)/' 's/row(3, fail)?/outer/' \
        's/row(3, fail)?/rows(fail)?/' 's/row(3, fail)?/false/' \
        's/row(3, fail)?/row(3)?/' 's/row(3, fail)?/row(true, fail)?/' \
        's/row(3, fail)?/row(3, fail)? + 1/' 's/last(\&two)/last(\&mut two)/' \
        's/let three/let three: [u8;3]/' 's/row(3, fail)?/row(3, two[0][0])?/'
    do
        sed "$change" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2>"$tmp/err"; then
            echo "accepted or unchanged: $change" >&2
            exit 1
        fi
        grep -q 'unsupported or invalid source' "$tmp/err"
    done
done
echo 'Checked inline row arrays, partial initialization and 11 invalid programs.'
