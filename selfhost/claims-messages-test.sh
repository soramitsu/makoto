#!/bin/sh
# Exercise the complete original diagnostic reader on all seven edit sites.
set -eu
driver=$1
seed=$2
checked=${3:-}
claims=${4:-formal/native/reconciliation/barrier_group/src/claims.mkt}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/claims-reader.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'TOML'
[package]
name = "claims_reader"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
TOML
{
    echo 'use std::bytes::find;'
    echo 'use std::bytes::starts_with;'
    echo 'use std::byte_fields::text_line;'
    echo 'use std::json_value::array_offsets;'
    echo 'use std::json_value::unsigned;'
    sed -n '/^fn messages(expected: /,/^}$/p' "$claims"
    cat <<'MKT'
fn accepted(rows: &[u8], log: &[u8]) -> bool uses alloc {
    match messages(&rows,&log) {
        Some(_) => true,
        None => false,
    }
}
fn main() uses alloc {
    let rows = b"[2,3,5,7,11,13,17]";
MKT
    for name in good bad_site bad_term bad_failure too_few
    do
        printf '    let %s = b"' "$name"
        for line in 2 3 5 7 11 13 17
        do
            term=rfl
            result=failed
            if [ "$line" = 13 ]; then
                case "$name" in
                    bad_site) line=12 ;;
                    bad_term) term=sorry ;;
                    bad_failure) result=ran ;;
                    too_few) continue ;;
                esac
            fi
            printf 'BarrierEdits.lean:%s:60: error: Tactic %s %s\\n' "$line" "$term" "$result"
        done
        printf '";\n'
    done
    cat <<'MKT'
    assert accepted(&rows,&good);
    assert !accepted(&rows,&bad_site);
    assert !accepted(&rows,&bad_term);
    assert !accepted(&rows,&bad_failure);
    assert !accepted(&rows,&too_few);
    assert !accepted(b"[]",&good);
    assert !accepted(b"[2,3,5,7,11,null,17]",&good);
    assert !accepted(&rows,b"");
}
MKT
} > "$tmp/src/main.mkt"
grep -Fq 'if row != unsigned(&expected,lines[n])? ||' "$tmp/src/main.mkt"
"$driver" lock "$tmp" > "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
"$driver" source "$tmp" | cmp "$tmp/input" -
for mode in seed checked; do
    if [ "$mode" = checked ] && [ -z "$checked" ]; then break; fi
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    if [ "$mode" = checked ]; then
        "$checked" < "$tmp/input" > "$tmp/program.c"
        n=$(grep -c '^example ' "$tmp/input")
        test "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = "$n"
        echo "All $n linked examples emitted."
        set -- "$@" -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    else
        "$seed" < "$tmp/input" > "$tmp/program.c"
    fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/program"
    "$tmp/program"
    echo "Claim diagnostics passed in $mode mode."
done

