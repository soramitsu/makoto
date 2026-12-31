#!/bin/sh
# Write the historical contract equations as sorted NAME<TAB>ROW lines.
#   sh equations.sh [--test]
# equations.mkt generates 3,720 rows without using the libraries they
# describe. equations.tsv holds the other 375. With --test the model's own
# tests run first. BIN selects the Makoto tools. SANITIZE=1 adds
# AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
tests=0
case $#:${1-} in
    0:) ;;
    1:--test) tests=1 ;;
    *) echo "usage: $0 [--test]" >&2; exit 2 ;;
esac
LC_ALL=C
export LC_ALL
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../../target/toolchain"}
if [ ! -x "$bin/makoto-package" ]; then
    echo "No Makoto tools in $bin." >&2
    exit 1
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-equations.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() {
    echo "$1" >&2
    exit 1
}
mkdir -p "$work/package/src"
cp "$here/equations.mkt" "$work/package/src/main.mkt"
for module in cells blake2_equations blake3_equations operator_equations ledger_equations frame_equations; do
    cp "$here/$module.mkt" "$work/package/src/"
done
cp "$here/../diagnostics/reference.mkt" "$work/package/src/"
{
    printf '[package]\nname = "equations"\nversion = "0.1.0"\nedition = "2027"\n\n'
    printf '[toolchain]\nmakoto = "0.2.0"\n\n[capabilities]\nio = true\nalloc = true\n'
} > "$work/package/Kamotsu.toml"
"$bin/makoto-package" build-checked "$work/package" > "$work/equations.c"
set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
if [ "$tests" = 1 ]; then
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$work/equations.c" -o "$work/tests"
    "$work/tests" >&2
fi
"${CC:-cc}" "$@" "$work/equations.c" -o "$work/equations"
"$work/equations" > "$work/generated"
sort -u "$work/generated" > "$work/model"
sort "$work/model" "$here/equations.tsv" > "$work/table"
value='[-A-Za-z0-9(),;#[]+'
if grep -Evq "^[A-Za-z0-9_]+::[A-Za-z0-9_]+	([]]|$value)+ => ([]]|$value)+\$" "$work/table"; then
    fail "Invalid contract syntax"
fi
[ -z "$(uniq -d "$work/table")" ] || fail "Duplicate equation"
# A function has at most one row for the same input.
[ -z "$(sed 's/ => .*//' "$work/table" | uniq -d)" ] || fail "Two results for the same input"
cut -f 1 "$work/table" | uniq > "$work/names"
cut -f 1 "$here/models.tsv" | sort | cmp -s - "$work/names" || fail "The functions differ from models.tsv."
if [ "$(wc -l < "$work/names")" -ne 182 ] || [ "$(wc -l < "$work/table")" -ne 4095 ] ||
    [ "$(shasum -a 256 < "$work/table" | cut -d ' ' -f 1)" != \
        71f260d34e6ebf9c485fd09d1dbe1c4c2a4c5b8f45774ebe4b4f46426afe8a52 ]; then
    fail "The equations have changed."
fi
cat "$work/table"
