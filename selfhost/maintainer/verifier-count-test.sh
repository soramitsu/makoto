#!/bin/sh
# Exercise the production sum and the receipt subtraction loop in
# isolation, including inputs that cannot fit in a real source package.
set -eu
regular=$1
checked=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
src=$here/tools/derive.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-count.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
{
    sed -n '/^fn statement_total(/,/^}/p' "$src"
    echo 'fn fits(expected: usize, totals: &[u64; 25], want: u64) -> bool {'
    sed -n '/^        let mut decoded = expected as u64;/,/^        }$/p' "$src"
    cat <<'MKT'
    return decoded == want;
}

fn main() {
    let full: [u64; 3] = [18446744073709551609, 4, 2];
    let first: [u64; 3] = [18446744073709551615, 1, 7];
    let last: [u64; 3] = [18446744073709551613, 1, 7];
    let empty: [u64; 3] = [0; 3];
    let all: u64 = statement_total(&full);
    let early: u64 = statement_total(&first);
    let late: u64 = statement_total(&last);
    let none: u64 = statement_total(&empty);
    assert all == 18446744073709551615;
    assert early == 0;
    assert late == 0;
    assert none == 0;
    let mut totals: [u64; 25] = [0; 25];
    let mut i: usize = 0;
    while i < 25
        decreases 25 - i
    {
        totals[i] = 17;
        let overflow: bool = fits(16, &totals, 0);
        let paid: bool = fits(17, &totals, 0);
        let rest: bool = fits(19, &totals, 2);
        assert !overflow;
        assert paid;
        assert rest;
        totals[i] = 0;
        i += 1;
    }
    totals[0] = 7;
    totals[24] = 11;
    let too_many: bool = fits(17, &totals, 0);
    let exact: bool = fits(18, &totals, 0);
    assert !too_many;
    assert exact;
}
MKT
} > "$work/input"
for tool in "$regular" "$checked"; do
    "$tool" < "$work/input" > "$work/app.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/app.c" -o "$work/app"
    "$work/app"
done
echo 'Checked the statement count boundaries and all 25 receipt categories in both modes.'
