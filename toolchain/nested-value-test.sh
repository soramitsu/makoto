#!/bin/sh
# A nested arm's final value determines the type of the outer binding.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-value.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
fn shifted(bits: u64, n: u32, width: u32) -> u64 {
    let out = if n > 0 {
        let amount = n-1;
        if amount >= width { 0u64 } else { bits << amount }
    } else {
        let half = bits >> 1;
        half
    };
    out
}
fn main() {
    assert shifted(19,0,64) == 9;
    assert shifted(1,64,64) == 9223372036854775808;
    assert shifted(1,65,64) == 0;
    assert shifted(13,2,3) == 26;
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
    "$tmp/test"
    for edit in 's/0u64/0u32/' \
        's/0u64/false/' \
        's/bits << amount/amount/' \
        's/bits << amount/bits << false/' \
        's/if amount >= width/if amount/' \
        's/let half = bits >> 1/let half = 2u32/' \
        's/let half = bits >> 1/let half = amount as u64/' \
        's/let out =/let out: u32 =/'; do
        change "$edit"
        rc=0
        "$compiler" < "$tmp/edited" > "$tmp/code.c" 2> "$tmp/err" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$tmp/code.c"; then
            echo "Unexpected translation status for $edit ($rc)" >&2
            exit 1
        fi
    done
    for edit in 's/amount >= width/amount > width/' 's/n > 0/n >= 0/'; do
        change "$edit"
        build "$tmp/edited"
        rc=0
        "$tmp/test" >"$tmp/out" 2>"$tmp/err" || rc=$?
        test "$rc" = 101
        grep -qx 'Makoto runtime check failed' "$tmp/err"
    done
done
echo 'Nested initializers passed four results, eight refusals and two arithmetic traps.'
