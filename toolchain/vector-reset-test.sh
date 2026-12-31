#!/bin/sh
# Repeated assignment to an owned byte buffer releases the old allocation.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-vector-reset.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
test "$#" -gt 0
ulimit -c 0
cat > "$tmp/input" <<'MKT'
fn main() -> u8 uses alloc {
    let mut data: Vec<u8> = vec_new();
    let mut i: usize = 0;
    while i < 40
        decreases 40 - i
    {
        if data.len() != 0 { return 1; }
        let ok = vec_try_reserve(&mut data, 1);
        if !ok { return 2; }
        vec_push(&mut data, 37);
        if data.len() != 1 || data[0] != 37 { return 3; }
        data = vec_new();
        i += 1;
    }
    if data.len() != 0 { return 4; }
    0
}
MKT
for tool do
    "$tool" < "$tmp/input" > "$tmp/code.c"
    flags=
    if [ "${SANITIZE:-0}" = 1 ]; then flags='-fsanitize=address,undefined -fno-sanitize-recover=all'; fi
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types $flags "$tmp/code.c" -o "$tmp/run"
    "$tmp/run"
    for change in 's/data = vec_new()/data = vec_new(2)/' \
        's/data = vec_new()/data = vec_new() + 1/' \
        's/data = vec_new()/data = vec_new/' \
        's/data = vec_new()/data = vec_new()()/' \
        's/data = vec_new()/i = vec_new()/' 's/let mut data/let data/'
    do
        sed "$change" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2>"$tmp/err"; then
            echo "accepted or unchanged: $change" >&2
            exit 1
        fi
        grep -q 'unsupported or invalid source' "$tmp/err"
    done
done
echo 'Checked repeated byte vector assignment and six invalid programs.'
