#!/bin/sh
# Compile two unchanged routines from barrier_group against their full linked imports.
set -eu
driver=$1
seed=$2
checked=$3
root=${4:-formal/native/reconciliation/barrier_group/src}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/quad-reader.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'TOML'
[package]
name = "quad_reader"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
TOML
{
    echo 'use std::c_tokens::definition_spans;'
    echo 'use std::bytes::copy;'
    echo 'use std::bytes::equal;'
    echo 'use std::bytes::starts_with;'
    echo 'use std::byte_fields::text_line;'
    sed -n '/^fn definition(model: /,/^}$/p' "$root/parts.mkt"
    sed -n '/^fn dependencies(source: /,/^}$/p' "$root/claims.mkt"
    cat <<'MKT'
fn inspect(text: &[u8], key: &[u8], want: &[u8]) -> Option<bool> uses alloc {
    let spans = definition_spans(&text,b"z")?;
    let code = definition(&text,&spans,&key)?;
    let copy = definition(&text,&spans,&key)?;
    Some(equal(&code,&want) && equal(&copy,&want))
}
fn main() uses alloc {
    let text = b"unit za()\n{\n}\nunit zz()\n{\n}\n";
    assert inspect(&text,b"za",b"unit za()\n{\n}") == Some(true);
    assert inspect(&text,b"zz",b"unit zz()\n{\n}") == Some(true);
    assert inspect(&text,b"zz",b"unit za()\n{\n}") == Some(false);
    assert inspect(&text,b"z",b"") == None;
    assert inspect(b"",b"z",b"") == None;
    assert inspect(b"unit za()\n{\n}\nunit za()\n{\n}\n",b"za",b"") == None;
    let cases = b"#print axioms arm_exit\n";
    let mixed = b"skip\n#print axioms run_related\n#print axioms other\n";
    let log = b"'NiuePay.Barrier.arm_exit' depends on axioms: [propext]\n";
    let logs = b"'NiuePay.Barrier.run_related' depends on axioms: [propext, Quot.sound]\n'NiuePay.Barrier.other' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
    assert dependencies(&cases,&log,true) == Some(1);
    assert dependencies(&cases,&log,false) == None;
    assert dependencies(&mixed,&logs,false) == Some(2);
    assert dependencies(&mixed,&logs,true) == None;
    assert dependencies(&mixed,&log,false) == None;
    assert dependencies(&cases,b"",true) == None;
    assert dependencies(b"",b"",false) == Some(0);
    assert dependencies(b"#print axioms bad-name\n",&log,true) == None;
}
MKT
} > "$tmp/src/main.mkt"
grep -Fq 'spans: &[[usize;4]]' "$tmp/src/main.mkt"
grep -Fq 'else if short { std::bytes::copy' "$tmp/src/main.mkt"
"$driver" lock "$tmp" > "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
"$driver" source "$tmp" | cmp "$tmp/input" -
for mode in seed checked; do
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
    echo "Definition and dependency readers passed in $mode mode."
done

