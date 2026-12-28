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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-declarations.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
for name in lex number tokens; do
    cp "$here/src/$name.mkt" "$here/src/$name.spec.mkt" "$pkg/src/"
done
cp "$here/tools/manifest.mkt" "$here/tools/manifest.spec.mkt" "$pkg/src/"
{
    echo 'mod lex;'
    echo 'mod files;'
    echo 'mod number;'
    echo 'mod tokens;'
    echo 'mod manifest;'
    for name in at ident skip next end same_token digit number_end; do echo "use lex::$name;"; done
    for name in manifest_name manifest_module manifest_02 manifest_dep_count manifest_dep manifest_end; do echo "use manifest::$name;"; done
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    echo 'use tokens::closing;'
    echo 'use tokens::opener;'
    echo 'use number::number_type;'
    sed -n '/^fn stop_record(/,/^fn headings(/p' "$here/tools/renderer.mkt" | sed '$d'
    sed -n '/^fn precedence(/,/^fn render_walk(/p' "$here/tools/renderer.mkt" | sed '$d'
    sed -n '/^fn signed_kind(/,/^}/p; /^fn chain_step(/,/^}/p; /^fn resets_chain(/,/^}/p; /^fn binder_index(/,/^}/p; /^fn control_count(/,/^}/p; /^fn current_slot(/,/^}/p' "$here/tools/renderer.mkt"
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
test "${hash%% *}" = dcf38a0a70ad9d1af248b56d8223687810941cd048e343ab20ca73bc7041c9e2
for edit in '/invariant p <= i \&\& i <= log.len()/d' \
    's/ || token_end <= token//' \
    's/if used >= 128 || !at/if !at/' \
    '/if advance <= body { return false; }/d' \
    '/if depth >= 127 { return 0; }/d' \
    '/if depth >= 128 { return 4; }/d' \
    's/stop < 4 || stop > 504 || //' \
    '/if index == 0 || index > 1017 { return false; }/d' \
    's/ || position > 18446744073709551615 - amount//' \
    's/if count > 128 { return 0; }//'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::' "$work/err"
done
# Check the scanner and counters directly, including the highest valid slots.
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn main() uses alloc {
    let mut counts: [u64; 128] = [0; 128];
    let first = chain_step(&mut counts, 127, false);
    let second = chain_step(&mut counts, 127, false);
    let third = chain_step(&mut counts, 127, false);
    assert first == 0 && second == 3 && third == 1 && counts[127] == 3;
    let reset = chain_step(&mut counts, 127, true);
    let absent = chain_step(&mut counts, 128, false);
    assert reset == 0 && absent == 4 && counts[127] == 0;
    counts[0] = 18446744073709551615;
    let too_long = chain_step(&mut counts, 0, false);
    assert too_long == 4 && counts[0] == 18446744073709551615;
    let mut scope: [u64; 513] = [0; 513];
    let mut other: [u64; 513] = [0; 513];
    scope[0] = 125;
    scope[503] = 72;
    scope[511] = 16;
    scope[512] = 19;
    let copied = copy_bindings(&scope, &mut other);
    assert copied && other[0] == 125 && other[503] == 72 && other[511] == 16 && other[512] == 19;
    scope[0] = 126;
    let too_many = copy_bindings(&scope, &mut other);
    let unaligned = copy_scope(&scope, &mut other, 5);
    let short = copy_scope(&scope, &mut other, 0);
    assert !too_many && !unaligned && !short && other[0] == 125;
    scope[2] = 18446744073709551614;
    let final = advance_control(&mut scope, 1);
    let overflow = advance_control(&mut scope, 1);
    assert final && !overflow && scope[2] == 18446744073709551615;
    let mut items: [u64; 513] = [0; 513];
    let mut fns: [u64; 1025] = [0; 1025];
    let code = b"mod a { pub struct Pair { x: u8, y: u8 } spec fn ok(n: int) -> bool { n == 0 } }";
    let mut types: Vec<u8> = vec_new();
    let typed = type_inventory(&code, &mut items, &mut types);
    assert typed && items[0] == 1 && items[4] == 1;
    let found = scan_functions(&code, &mut fns);
    assert found && fns[0] == 1;
    let mut head: Vec<u8> = vec_new();
    let named = model_head(&code, &items, &fns, 1, &mut head);
    assert named && head.len() > 0;
    let mut empty: Vec<u8> = vec_new();
    let invalid = model_head(&code, &items, &fns, 1018, &mut empty);
    assert !invalid && empty.len() == 0;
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
echo 'Matched 1,919 declaration goals, rejected ten mutations and ran ten assertions in both modes.'

