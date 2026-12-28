#!/bin/sh
# The two pinned Kagemusha closures have different dependencies. Reject
# the incomplete closure even when the other set of pins is installed.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
mode=$5
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-kagemusha-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Kagemusha package failed ($1)" >&2; exit 1; }
link() {
    set -- -std=c11 -pthread -Werror=return-type -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/case.c" -o "$tmp/program"
}
"$package" lock "$catalog/kagemusha" > "$tmp/lock"
"$package" source "$catalog/kagemusha" > "$tmp/source"
"$package" locked "$catalog/kagemusha" "$tmp/lock" > "$tmp/locked"
cmp "$tmp/source" "$tmp/locked" || fail drift
case "$mode" in
    current) modules=23; specs=22; examples=524; tests=8 ;;
    ports) modules=27; specs=26; examples=561; tests=12 ;;
    *) fail "expected current or ports" ;;
esac
[ "$(grep -c '^#file ' "$tmp/locked")" -eq "$modules" ] || fail files
[ "$(grep -c '^#spec ' "$tmp/locked")" -eq "$specs" ] || fail contracts
[ "$(grep -c '^#proof ' "$tmp/locked")" -eq 1 ] || fail proofs
[ "$(grep -c '^example ' "$tmp/locked")" -eq "$examples" ] || fail examples
[ "$(grep -c '^#\[test\]' "$tmp/locked")" -eq "$tests" ] || fail tests
if [ "$mode" = current ]; then
    if grep -q '^#file pasta_hash$' "$tmp/locked"; then fail "unexpected module"; fi
    for tool in "$regular" "$checked"; do
        rc=0
        "$tool" < "$tmp/locked" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 1 ] || fail "missing dependency accepted"
        grep -Fq 'pasta_hash::fp_hash_packed_bytes' "$tmp/error" || fail "unexpected refusal"
    done
    echo 'Kagemusha rejected the missing pasta_hash dependency in both modes.'
    exit 0
fi
grep -q '^#file pasta_hash$' "$tmp/locked" || fail "missing module"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/locked" > "$tmp/case.c" || fail compile
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/case.c")" -eq "$tests" ] || fail "test count"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/case.c")" -eq "$examples" ] || fail coverage
    fi
    link
    "$tmp/program" || fail tests
done
echo 'Kagemusha passed 27 locked modules, 561 checked proposals and 12 offline tests.'
