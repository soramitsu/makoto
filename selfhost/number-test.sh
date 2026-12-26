#!/bin/sh
# Every accepted separator occurs between two digits of the active radix.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-numbers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/numbers" <<'MKT'
const LIMIT: usize = 67_108_864;
fn main() {
    assert LIMIT == 0x0400_0000usize;
    assert 0o7_5_5u16 == 493;
    assert 0o1_777_777_777_777_777_777_777u64 == u64::MAX;
    assert 0b1111_0000u8 == 0xf_0u8;
    assert 0x7fff_ffffi32 == 2_147_483_647i32;
    assert -9_223_372_036_854_775_808i64 == i64::MIN;
    assert 18_446_744_073_709_551_615u64 == 0xffff_ffff_ffff_ffffu64;
}
MKT
for compiler do
    "$compiler" < "$tmp/numbers" > "$tmp/numbers.c"
    cc -O0 -std=c11 -Werror=return-type "$tmp/numbers.c" -o "$tmp/numbers-test"
    "$tmp/numbers-test"
    for token in '0x_1' '0b1_2' '0b1__0' '0o8' '0o' '0o_7' '0o7_' '0o7_u8' '0o7__1' \
        '0o2_000_000_000_000_000_000_000u64' '18_446_744_073_709_551_616u64' \
        '0x1_ffff_ffff_ffff_ffff' '1_u8' '1__0' '1_' '1_000x' '0X1' '1u128' '1i128'; do
        printf 'fn main() { if false { let n: u64 = %s; } }\n' "$token" > "$tmp/wrong"
        status=0
        "$compiler" < "$tmp/wrong" > "$tmp/unused" 2> "$tmp/log" || status=$?
        if [ "$status" != 1 ]; then
            printf 'Expected rejection for %s, got %d\n' "$token" "$status" >&2
            exit 1
        fi
    done
done
echo 'Radix, digit separator, suffix and overflow controls passed.'
