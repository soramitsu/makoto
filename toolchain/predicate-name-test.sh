#!/bin/sh
# The model and the executable have different signatures and results.
# The checked build must evaluate the model in the declaring module.
set -eu
seed=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-predicate-names.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod describe;
mod action;
fn main() {
    assert describe::keep(12) == 12;
    assert action::lower(12) == 0;
}
#file describe
pub fn keep(n: u64) -> u64 { n }
#file action
pub fn lower(n: u64) -> u64 { 0 }
#spec describe
pub spec fn lower(n: u64) -> int { n as int }
pub fn keep(n: u64) -> u64
    ensures result == lower(n);
example keep(12) admits 12;
example keep(12) forbids 0;
#spec action
pub fn lower(n: u64) -> u64
    ensures result == 0;
MKT
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/good.c"
    for flags in '' '-DMAKOTO_TEST'; do
        "${CC:-cc}" -std=c11 -Werror=return-type $flags "$tmp/good.c" -o "$tmp/good"
        "$tmp/good"
    done
    while IFS= read -r change; do
        sed "$change" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad"; then exit 1; fi
        status=0
        "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || status=$?
        if [ "$status" != 1 ]; then
            printf 'Expected name conflict for %s (got status %s)\n' "$change" "$status" >&2
            exit 1
        fi
    done <<'CHANGES'
s/#file describe/#file describe use action::lower;/
s/#spec describe/#spec describe use action::lower;/
s/#file describe/#file describe fn lower(n: u8) -> u8 { 1 }/
s/pub spec fn lower/pub spec fn lower(n:u64) -> int { 0 } pub spec fn lower/
s/pub spec fn lower/pub spec fn keep/
CHANGES
done
echo 'Local model names and five name conflicts passed in both modes.'
