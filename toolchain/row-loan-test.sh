#!/bin/sh
# A shared argument can borrow one row of a mutable local for one call.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-loan.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
ulimit -c 0
cat > "$tmp/input" <<'MKT'
struct Group {
    names: Vec<Vec<u8>>,
    values: Vec<Vec<u8>>,
}
fn check_row(s: &[u8], more: &[Vec<u8>]) -> bool {
    s.len() == 1 && s[0] == 19 && more.len() == 1
}
fn build(ok: bool) -> Option<Group> uses alloc {
    let mut names: Vec<Vec<u8>> = vec_new();
    let mut values: Vec<Vec<u8>> = vec_new();
    let mut name: Vec<u8> = vec_new();
    let value: Vec<u8> = vec_new();
    let ready = vec_try_reserve(&mut name, 1);
    if !ready { return None; }
    vec_push(&mut name, 19);
    let slot = vec_try_reserve(&mut names, 1);
    if !slot { return None; }
    vec_push(&mut names, name);
    let room = vec_try_reserve(&mut values, 1);
    if !room { return None; }
    vec_push(&mut values, value);
    let pos: usize = 0;
    if !check_row(&names[pos], &values) { return None; }
    if !ok { return None; }
    Some(Group { names: names, values: values })
}
fn main() -> u8 uses alloc {
    let x = build(true);
    match x {
        Some(g) => { if g.names.len() != 1 || g.values.len() != 1 { return 1; } }
        None => { return 2; }
    }
    let y = build(false);
    match y {
        Some(_) => { return 3; }
        None => {}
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
    for change in 's/check_row(\&names\[pos\], \&values)/check_row(\&names[pos], \&names)/' \
        's/check_row(\&names\[pos\]/check_row(\&mut names[pos]/' \
        's/check_row(\&names\[pos\]/check_row(names[pos]/' \
        's/let pos: usize = 0;/let pos: bool = false;/' \
        's/values: values/values: names/' \
        's/if !ok/let alias: \&[u8] = \&names[pos]; if !ok/'
    do
        sed "$change" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2>"$tmp/err"; then
            echo "accepted or unchanged: $change" >&2
            exit 1
        fi
        grep -q 'unsupported or invalid source' "$tmp/err"
    done
done
echo 'Checked shared row loans, two-field ownership transfer and six invalid programs.'
