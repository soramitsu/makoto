#!/bin/sh
# Run from the source checkout. The kit and the tools are separate inputs.
set -eu
export LC_ALL=C
case $# in
    1) test "$1" = --self-test || exit 2 ;;
    2|3) verify=$1; kit=$2 ;;
    *) echo "usage: $0 --self-test | VERIFY_LIBRARIES EXTRACTED_KIT [ROOT]" >&2; exit 2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
src=$here/../../toolchain
bin=${BIN:-target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proposals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/proposals.mkt" "$tmp/main.mkt"
for ext in mkt spec.mkt; do
    cp "$src/tools/files.$ext" "$src/src/lex.$ext" "$tmp/"
done
sh "$src/input.sh" "$tmp" files lex > "$tmp/source"
"$bin/makoto-seed" < "$tmp/source" > "$tmp/check.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/check.c" -o "$tmp/check"

# Check positive and negative examples, including a primitive receiver,
# nested parentheses, a comment and a literal containing a closing delimiter.
cat > "$tmp/input" <<'MKT'
// example hidden() forbids true;
example same(b") example", Some((2))) admits true;
example u64::cmp(3, 4) forbids 0;
example unit();
MKT
cat > "$tmp/good" <<'C'
m_bool admitted=1;
check(admitted);
m_bool admitted=1;
check(!admitted);
m_bool admitted=1;
check(admitted);
check(fflush(stdout)==0);return code;}
C
test "$("$tmp/check" "$tmp/input" < "$tmp/good")" = 3
reject() {
    sed "$1" "$tmp/good" > "$tmp/bad"
    rc=0
    "$tmp/check" "$tmp/input" < "$tmp/bad" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 1
    test ! -s "$tmp/out"
    grep -Fq 'differs from its ordered example declarations' "$tmp/err"
}
reject '1,2d'
reject '1p'
reject '4d'
reject '2s/(admitted)/(!admitted)/;4s/(!admitted)/(admitted)/'
reject '6p'
reject '$d'
reject '1i\
#error unsupported Makoto example at byte 1
'
reject '$s/^/f_main();/'
printf 'fn main() {}\n' > "$tmp/input"
for entry in 'f_main();' 'code = f_main();'; do
    printf '%scheck(fflush(stdout)==0);return code;}\n' "$entry" > "$tmp/empty"
    test "$("$tmp/check" "$tmp/input" < "$tmp/empty")" = 0
done
reject '1,2!d'
reject '1,6d;s/^/f_main();/;s/}$//'
echo 'Checked the example reader and ten rejection cases.'
if [ "$#" = 1 ]; then exit 0; fi

"$verify" "$kit"
roots=0
total=0
while read -r dir lock; do
    name=${dir##*/}
    if [ "$#" = 3 ] && [ "$name" != "$3" ]; then continue; fi
    "$bin/makoto-package" lock "$kit/$dir" | cmp - "$kit/$lock"
    "$bin/makoto-package" locked "$kit/$dir" "$kit/$lock" > "$tmp/input"
    "$bin/makoto-checked" < "$tmp/input" > "$tmp/output.c"
    n=$("$tmp/check" "$tmp/input" < "$tmp/output.c") || {
        echo "Failed to match examples for $dir" >&2
        exit 1
    }
    printf '%s\t%s\n' "$name" "$n"
    roots=$((roots + 1))
    total=$((total + n))
done < "$kit/roots.tsv"
if [ "$#" = 3 ]; then
    test "$roots" = 1
else
    test "$roots" = 118
    test "$total" = 25398
fi
"$verify" "$kit"
echo "Matched $total ordered example checks across $roots package roots."
