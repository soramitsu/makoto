#!/bin/sh
# Exercise reflexivity on complete terms and matching pairs of truncated
# constructor paths. The two sides of a malformed pair can be identical.
set -eu
regular=$1
checked=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-closed.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
{
    sed -n '/^pub fn bytes_equal(/,/^}/p' "$here/tools/files.mkt" | sed 's/^pub //'
    for name in arc_at arc_word arc_constructor arc_closed_equal; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/derive.mkt"
    done
    echo 'fn main() {'
    n=0
    check_case() {
        n=$((n + 1))
        printf '    let case%s = arc_closed_equal(b"%s = %s");\n' "$n" "$1" "$2"
        printf '    assert case%s == %s;\n' "$n" "$3"
    }
    left=MakotoPkg.m_a.sf_read
    right=MakotoPkg.m_flag.T_bool.v_true
    check_case "$left" "$left" true
    check_case "($left $right)" "($left $right)" true
    check_case "$left" "MakotoPkg.m_b.sf_read" false
    check_case "($left $right)" "($left $right" false
    for bad in '' 'MakotoPkg.m_' 'MakotoPkg.m_a.sf_' "($left)" "($left $right" \
        "($left MakotoPkg.m_)" "($left MakotoPkg.m_flag.T_)" \
        "($left MakotoPkg.m_flag.T_bool.v_)" "($left $right.)"; do
        check_case "$bad" "$bad" false
    done
    echo '}'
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
echo 'Checked two reflexive claims and eleven mismatched or incomplete expressions in both modes.'
