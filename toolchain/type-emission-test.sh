#!/bin/sh
# A failed declaration must poison a partial C translation, even if its
# prefix is already a complete and syntactically valid runtime.
set -eu
test "$#" -gt 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-emission.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
for tool do
    printf '%s\n' '#[derive(Copy)] struct Model { entry: usize }' 'fn main() {}' |
        "$tool" > "$work/good.c"
    "${CC:-cc}" -std=c11 -fsyntax-only "$work/good.c"
    for invalid in 'enum Bad { NotAllowed(Vec<u8>) } fn main() {}' \
        '#[derive(Copy)] struct Model { entry: usize, extra: Vec<u8> } fn main() {}' \
        'const INVALID: usize = false; fn main() {}' \
        'fn main() { let broken: usize = false; }'; do
        rc=0
        printf '%s\n' "$invalid" | "$tool" > "$work/bad.c" 2> "$work/why" || rc=$?
        test "$rc" = 1
        grep -q '^makoto-seed: unsupported or invalid source near:' "$work/why"
        grep -q '^#error Makoto translation failed$' "$work/bad.c"
        if "${CC:-cc}" -std=c11 -fsyntax-only "$work/bad.c" 2> "$work/cc"; then
            echo "Invalid input left valid C ($invalid)" >&2
            exit 1
        fi
    done
done
echo 'Type emission passed with four poisoned outputs.'
