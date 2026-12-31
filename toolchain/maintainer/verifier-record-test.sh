#!/bin/sh
# Exercise the actual delimiter scan and record loop. The two one-byte
# predicates isolate framing from arithmetic and supplementary proof search.
set -eu
regular=$1
checked=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-framing.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
{
    sed -n '/^pub fn statement_stop(/,/^}/p' "$here/tools/binding.mkt" | sed 's/^pub //'
    sed -n '/^fn prove_all(/,/^}/p; /^fn check_records(/,/^}/p' "$here/tools/derive.mkt"
    cat <<'MKT'
fn establish_statement(s: &[u8]) -> bool {
    return s.len() == 1 && s[0] == 65;
}
fn supplemental(s: &[u8], defs: &[u8], profile: u64) -> bool {
    return s.len() == 1 && s[0] == 66 && defs.len() == 1 && defs[0] == 67 && profile == 2;
}
fn main() uses alloc, io {
MKT
    n=0
    record() {
        n=$((n + 1))
        width=$(printf '%s\n' "$1" | awk -F, '{print NF}')
        printf '    let input%s: [u8; %s] = [%s];\n' "$n" "$width" "$1"
        printf '    let result%s: bool = prove_all(&input%s, %s, %s, %s, false);\n' "$n" "$n" "$2" "$3" "$4"
        printf '    assert result%s == %s;\n' "$n" "$5"
    }
    record '49,0,65,0' 0 1 0 true
    record '49,0,65,0,50,0,65,0' 0 2 0 true
    record '67,0,49,0,66,0' 2 1 2 true
    record '67,0' 2 0 2 true
    record '49' 0 1 0 false
    record '49,0' 0 1 0 false
    record '49,0,65' 0 1 0 false
    record '49,0,0' 0 1 0 false
    record '0,65,0' 0 1 0 false
    record '49,0,65,0,0' 0 1 0 false
    record '49,0,65,0' 5 0 0 false
    record '49,0,65,0' 0 0 0 false
    record '49,0,65,0' 0 2 0 false
    record '49,0,65,0,50,0,65' 0 2 0 false
    record '49,0,65,0,50,0,66,0' 0 2 2 false
    record '67,0,49,0,66,0' 2 1 0 false
    record '68,0,49,0,66,0' 2 1 2 false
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
echo 'Four valid and thirteen invalid record streams checked in both modes.'
