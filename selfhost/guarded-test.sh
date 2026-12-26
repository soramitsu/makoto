#!/bin/sh
# Exercise the congruence selector separately from general proof search.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-guarded.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

cat > "$tmp/main.mkt" <<'MKT'
mod logic;
mod reduce;
mod statement;
mod files;
mod witness;
use logic::congruence_only;
use files::argument;
use files::read_file;

fn main() -> u8 uses env, fs, alloc {
    let mut path: Vec<u8> = vec_new();
    let mut data: Vec<u8> = vec_new();
    if !argument(1, &mut path) || !read_file(&path, &mut data) { return 2; }
    if congruence_only(&data) { return 0; }
    return 1;
}
MKT
set -- logic reduce statement files witness
for module do
    cp "$here/tools/$module.mkt" "$here/tools/$module.spec.mkt" "$tmp/"
done
"$here/input.sh" "$tmp" "$@" > "$tmp/guarded.input"
"$compiler" < "$tmp/guarded.input" > "$tmp/guarded.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/guarded.c" -o "$tmp/guarded"

check_guard() {
    printf '%b' "$3" > "$tmp/statement"
    code=0
    "$tmp/guarded" "$tmp/statement" || code=$?
    if [ "$code" != "$2" ]; then
        echo "Unexpected guarded congruence result for $1 (got $code, expected $2)" >&2
        exit 1
    fi
}

# If the guard is false, these implications force x1_b to be false.
# Thus observing true rules out the false branch. Neither the guard nor
# the equality is available in isolation when the implication is vacuous.
start='∀ (x0_g : Bool) (x0_a : Bool) (x1_b : Bool),\n  '
conditional="${start}(h1 : (x0_g = false) → (x0_a = false)) →\n  "
pair="${conditional}(h2 : (x0_g = false) → (x1_b = x0_a)) →\n  "
check_guard contradiction 0 "${pair}(h3 : x1_b = true) →\n  x0_g = true"
check_guard reversed-equality 0 "${conditional}(h2 : (x0_g = false) → (true = x0_a)) →\n  x0_g = true"
check_guard changed-observation 1 "${pair}(h3 : x1_b = false) →\n  x0_g = true"
check_guard other-guard 1 "${conditional}(h2 : (x0_g = true) → (x0_a = true)) →\n  x0_g = true"
check_guard other-target 1 "${conditional}(h2 : (x0_g = false) → (x1_b = true)) →\n  x0_g = true"
check_guard false-antecedent 1 "${pair}(h3 : x0_g = true) →\n  x0_a = false"
check_guard conditional-equality 1 "${pair}(h3 : x0_g = true) →\n  x1_b = x0_a"
check_guard missing-guard 1 "${conditional}x0_g = true"
echo 'Guarded congruence and false antecedent controls passed.'
