#!/bin/sh
# Extract the actual verifier functions before loan lifting, so the
# identity is independent of unrelated offsets in the full source.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-module-scan.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
cp "$here/src/lex.mkt" "$here/src/lex.spec.mkt" "$pkg/src/"
{
    echo 'mod lex;'
    echo 'mod files;'
    for name in at ident skip next end; do echo "use lex::$name;"; done
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in index_frame frame_mark frame_part buffer_frame library_scope mark_imports import_scope earlier module_order; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/derive.mkt"
    done
    echo 'fn main() {}'
} > "$work/group"
"$lift" < "$work/group" > "$pkg/src/main.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
# Every statement from the independently verified S0 native release.
test "${hash%% *}" = afd13f7b5c79b2d4ef353e4010854244021da642782596b144e082efc9f57b6b
for edit in '/if tag <= p { return false; }/d' \
    '/if advance <= prior { return false; }/d' \
    '/if before > names.len() || before > 128/d' \
    '/if step <= p { return false; }/d' \
    '/if left <= a || left > root.len()/d' \
    '/if i >= 128 { return false; }/d'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent: $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/bad"
    grep -Eq '^Cannot establish main::(buffer_frame|library_scope|mark_imports|import_scope|earlier|module_order)#' "$work/err"
done
# Exercise the checks on actual definitions as well as their bounds.
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn main() uses alloc {
    let input = b"mod z;\nmod gone;\nmod a;\nfn main() {}\n#file z\nfn f() {}\n#spec z\n\n#file gone\nfn g() {}\n#spec gone\n\n#file a\nuse z::f;\n#spec a\n\n";
    let root = b"mod z;\nmod gone;\nmod a;\nfn main() {}\n";
    let mut marks: Vec<u8> = vec_new();
    let indexed = index_frame(&input, &mut marks);
    assert indexed;
    let mut order: Vec<u8> = vec_new();
    let sorted = module_order(&root, &mut order);
    assert sorted && bytes_equal(&order, b"mod a;\nmod gone;\nmod z;\n");
    let mut scope: Vec<u8> = vec_new();
    let scoped = library_scope(&root, b"gone", &mut scope);
    assert scoped && bytes_equal(&scope, b"mod z;\nmod gone;\nfn main() {}\n");
    let mut imports: Vec<u8> = vec_new();
    let closed = import_scope(&input, &marks, &root, &mut imports);
    assert closed && bytes_equal(&imports, b"mod z;\nmod a;\nfn main() {}\n");
    let mut missing: Vec<u8> = vec_new();
    let bad = library_scope(&root, b"bad", &mut missing);
    assert !bad;
    let dup = library_scope(b"mod a;\nmod a;\nfn main() {}\n", b"a", &mut missing);
    assert !dup;
    let mut illegal: Vec<u8> = vec_new();
    let forward = import_scope(&input, &marks, b"mod a;\nfn main() {}\n", &mut illegal);
    assert !forward;
    let one = buffer_frame(b"#file x\n#spec x\n", b"mod x;\nfn main() {}\n");
    assert one;
    let wrong = buffer_frame(b"#file y\n#spec x\n", b"mod x;\nfn main() {}\n");
    assert !wrong;
    assert !earlier(&root, 99, 4);
    assert earlier(b"a ab", 0, 2);
}
MKT
sed -n '/^#file lex/,$p' "$work/source" >> "$work/run"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    "$work/program"
done
echo 'Matched 709 module statements, rejected six removed guards and ran 11 assertions in both modes.'
