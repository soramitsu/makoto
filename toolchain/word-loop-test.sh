#!/bin/sh
# Half-open ranges retain the suffixed lower endpoint's unsigned type.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-loop.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
fn word(n: u32) -> u32 {
    let mut count = 0u32;
    for i in 0u32..n
        invariant i <= n && count == i
    {
        count = i + 1;
    }
    count
}
fn main() {
    assert word(3) == 3;
    let mut n = 0usize;
    for a in 254u8..255u8 {
        let b: u8 = a;
        assert b == 254;
        n += 1;
    }
    for b in 65533u16..65535u16 {
        let half: u16 = b;
        assert half >= 65533;
        n += 1;
    }
    for c in 18446744073709551614u64..18446744073709551615u64 {
        let high: u64 = c;
        assert high == 18446744073709551614u64;
        n += 1;
    }
    for d in 5u32..2u32 { n += 1; }
    assert n == 4;
}
MKT
for tool do
    "$tool" < "$work/input" > "$work/output.c"
    (
        set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
        if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
        "${CC:-cc}" "$@" "$work/output.c" -o "$work/app"
        "$work/app"
    )
    for change in 's/255u8/255u16/' 's/65535u16/65536/' 's/0u32\.\.n/0usize..n/' \
        's/let high: u64/let high: usize/' 's/count = i + 1/i = 1/' \
        's/assert n == 4/assert d == 4/'; do
        sed "$change" "$work/input" > "$work/edit"
        if cmp -s "$work/input" "$work/edit"; then exit 1; fi
        rc=0
        "$tool" < "$work/edit" > "$work/output.c" 2>"$work/error" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error' "$work/output.c"; then
            echo "Expected refusal for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'Unsigned ranges passed four widths and six refusals.'
