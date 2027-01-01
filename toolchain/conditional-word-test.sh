#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-conditional-word.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Word arithmetic in conditional indexes failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
cat > "$work/main.mkt" <<'MKT'
fn digit(n: u16, decimal: bool) -> u8 {
    let chars = b"0123456789abcdef";
    let base = 10u16;
    let index = (if decimal { n % base } else { n % 16 }) as usize;
    let v = chars[(if decimal { n % 10 } else { n % 16 }) as usize];
    assert chars[index] == v;
    v
}
fn main() {
    let a = digit(31, true);
    let b = digit(31, false);
    assert a == 49 && b == 102;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
for change in 's/n % base/n % false/' \
    's/n % base/n % missing/' \
    's/n % 16/n % 16u8/' \
    's/n % 10/n % 10u64/' \
    's/n % 16/n == 16/' \
    's/if decimal/if n/' \
    's/else { n % 16 }/else { false }/'
do
    mutate "$change"
    for tool in "$seed" "$checked"; do
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
    done
done
echo "Word arithmetic in conditional indexes passed both modes, 0 traps and 7 refusals."
