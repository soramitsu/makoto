#!/bin/sh
# Calculate a proof-only offset after converting the base to int.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integer-offset.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
fn main() {
    let mut rows = [3usize, 5, 7];
    rows::change(&mut rows, 2, 2, 1);
    assert rows[0] == 3 && rows[1] == 5 && rows[2] == 0;
    rows::difference(3, 7);
}
#file rows
pub fn change(mem: &mut [usize], base: usize, n: usize, ghost src: int)
    requires 0 < n && n <= base && base < mem.len() && 0 <= src && src < n
{
    ghost let prior = base as int - n + src;
    let mut j = 0usize;
    while j < 2
        invariant j <= 2 && mem.len() == old(mem).len() && mem[prior] == old(mem)[prior]
        decreases 2 - j
    {
        mem[base] = 0;
        proof { assert prior == 1 && mem[prior] == 5; }
        j = j + 1;
    }
}
pub fn difference(x: usize, y: usize) {
    ghost let delta = x as int - y;
    ghost let sum = x as int + y;
    proof {
        assert delta == -4;
        assert sum == 10;
    }
}
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    for change in 's/ghost let prior/let prior/' \
        's/ghost let prior/ghost let base/' \
        's/prior = base/prior = absent/' \
        's/base as int - n + src/base - n + src/' \
        's/base as int - n + src/base as usize - n + src/' \
        's/base as int - n + src/base as int -/' \
        's/base as int - n + src/base as int +/' \
        's/base as int - n + src/base as int + missing/' \
        's/base as int - n + src/base as int - true/' \
        's/base as int - n + src/base as int - n + false/' \
        's/base as int - n + src/base as int - n + mem/' \
        's/base as int - n + src/base as int - n + prior/' \
        's/base as int - n + src/base as int * n/' \
        's/base as int - n + src/base as int - n + src extra/' \
        's/mem\[base\] = 0;/mem[prior] = 0;/' \
        's/mem\[base\] = 0;/mem[base] = prior as usize;/' \
        's/mem\[base\] = 0;/let hidden = prior; mem[base] = 0;/' \
        's/mem\[base\] = 0;/prior = 3; mem[base] = 0;/' \
        's/let mut j = 0usize;/let mut j = prior as usize;/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/base as int - n + src/base as int - n - src/' \
        's/base as int - n + src/base as int + n + src/' \
        's/prior == 1/prior == 0/' \
        's/mem\[prior\] == 5/mem[prior] == 7/' \
        's/delta == -4/delta == 4/' \
        's/sum == 10/sum == 11/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'integer-offset-test passed with 19 refusals and six traps.'
