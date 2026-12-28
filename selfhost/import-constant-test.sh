#!/bin/sh
set -eu
first=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-imported-constants.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod consume;
mod values;
mod other;
fn main() {
    assert consume::answer() == 42;
    assert other::NUMBER == 78;
}
#file consume
use values::Snapshot;
use values::SEED;
use values::NUMBER;
pub fn answer() -> u64 {
    let copy: Snapshot = SEED;
    return copy.n + NUMBER;
}
#file values
fn spare() {}
#file other
// The exported constants are defined in the companion.
#spec consume
use values::BONUS;
pub fn answer() -> u64
    ensures result == BONUS + NUMBER;
#spec values
#[derive(Copy)]
pub struct Snapshot { pub n: u64 }
pub const SEED: Snapshot = Snapshot { n: 40 };
pub const NUMBER: u64 = 2;
pub const BONUS: u64 = 40;
#spec other
pub const NUMBER: u64 = 78;
pub const UNUSED: u8 = 255;
MKT

for compiler in "$first" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/main.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/main.c" -o "$tmp/main"
    "$tmp/main"
    while IFS= read -r change; do
        sed "$change" "$tmp/input" > "$tmp/invalid"
        if cmp -s "$tmp/input" "$tmp/invalid"; then echo "No change for $change" >&2; exit 1; fi
        status=0
        "$compiler" < "$tmp/invalid" > "$tmp/bad.c" 2> "$tmp/error" || status=$?
        if [ "$status" != 1 ]; then
            printf 'Expected refusal for %s (got status %s)\n' "$change" "$status" >&2
            exit 1
        fi
    done <<'CHANGES'
s/use values::NUMBER;/use values::NUMBER; use values::NUMBER;/
s/use values::NUMBER;/use values::NUMBER; use other::NUMBER;/
s/use values::NUMBER;/use values::NUMBER; use values::BONUS;/
s/use values::NUMBER;/use values::NUMBER; use values::MISSING;/
s/use values::NUMBER;/use values::NUMBER; const NUMBER: u64 = 4;/
s/use values::BONUS;/use values::BONUS; const NUMBER: u64 = 4;/
s/use values::NUMBER;/use consume::NUMBER;/
s/use values::NUMBER;/use absent::NUMBER;/
s/use values::SEED;/use other::SEED;/
s/pub const SEED/const SEED/
s/pub const NUMBER: u64 = 2;/const NUMBER: u64 = 2;/
s/use values::NUMBER;//
s/use values::SEED;//
s/return copy.n/SEED.n = 0; return copy.n/
s/return copy.n/NUMBER = 0; return copy.n/
s/fn spare()/use consume::answer; fn spare()/
s/pub const NUMBER: u64 = 78;/const NUMBER: u64 = 78;/
s/pub const NUMBER: u64 = 78;/pub const : usize = 4; pub const NUMBER: u64 = 78;/
s/UNUSED: u8 = 255/UNUSED: u8 = 256/
s/pub const UNUSED: u8 = 255;/pub const UNUSED: u8 = ;/
s/pub const UNUSED: u8 = 255;/pub fn missing();/
s/pub const UNUSED: u8 = 255;/pub const NUMBER: u64 = 7;/
CHANGES
done
echo 'Constant-only companions, imported constants and 22 refusals passed in both modes.'
