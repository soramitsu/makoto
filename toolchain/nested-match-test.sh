#!/bin/sh
# A nested match arm reads its scrutinee once and only in the selected
# outer branch. Distinct counters expose skipped and duplicated reads.
set -eu
seed=${1:?supply seed compiler}
checked=${2:?supply checked compiler}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-match.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/program" <<'MKT'
fn word(fallback: usize) -> usize uses io {
    match read_byte() {
        Some(high) => match read_byte() {
            Some(low) => (high as usize) * 256 + low as usize,
            None => fallback,
        },
        None => fallback,
    }
}
fn optional(v: bool, n: u8) -> Option<u8> {
    if v { return Some(n); }
    None
}
fn nested(v: bool, flag: bool) -> u8 {
    match optional(v, 3) {
        None => 0,
        Some(x) => match optional(flag, 4) {
            None => x,
            Some(y) => x + y,
        },
    }
}
fn main() uses io {
    assert nested(false, true) == 0;
    assert nested(true, false) == 3;
    assert nested(true, true) == 7;
    let a = word(65536);
    let b = word(65537);
    print_uint(a as u64);
    print_str(" ");
    print_uint(b as u64);
    println();
}
MKT
reject() {
    sed "$1" "$work/program" > "$work/bad"
    if cmp -s "$work/program" "$work/bad"; then echo "Missing mutation $1" >&2; exit 1; fi
    code=0
    "$compiler" < "$work/bad" > "$work/no.c" 2> "$work/stderr" || code=$?
    if [ "$code" != 1 ]; then echo "Expected refusal $1, got $code" >&2; exit 1; fi
}
for compiler in "$seed" "$checked"; do
    "$compiler" < "$work/program" > "$work/good.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$work/good.c" -o "$work/good"
    [ "$("$work/good" </dev/null)" = '65536 65537' ]
    [ "$(printf '\001' | "$work/good")" = '65536 65537' ]
    [ "$(printf '\001\002\003' | "$work/good")" = '258 65537' ]
    [ "$(printf '\001\002\003\004' | "$work/good")" = '258 772' ]
    reject 's/None => x,/Some(z) => z,/'
    reject '/None => x,/d'
    reject 's/None => x,/None => y,/'
    reject 's/None => 0,/None => x,/'
    reject 's/Some(y) => x + y,/Some(y) => true,/'
    reject 's/Some(y) => x + y,/Some(y) => x + y, None => 2,/'
    reject 's/Some(y) => x + y,/Some(y) => x + y, _ => 0,/'
    reject 's/match optional(flag, 4)/match unknown()/'
    reject 's/Some(low) =>/Some(low) +>/'
done
echo 'Nested tail matches and nine capture and exhaustiveness controls passed.'
