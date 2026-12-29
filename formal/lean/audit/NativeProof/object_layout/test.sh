#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/object-layout.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${OBJECT_LAYOUT:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    OBJECT_LAYOUT=$work/target/debug/object_layout
fi
types=$here/types.tsv
layout() {
    printf '%s' "$1" >"$work/query"
    "$OBJECT_LAYOUT" layout "$types" "$work/query" >"$work/result"
    printf '%s' "$2" >"$work/expected"
    cmp "$work/result" "$work/expected"
}
reject() {
    local rc=0 reason=$1
    shift
    "$OBJECT_LAYOUT" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}
layout 'const mk_s6 *restrict *const' '[8,8,[]]'
layout 'mk_s6[7]' '[336,8,[]]'
layout 'mk_s6' '[48,8,[["f0","mk_s5",0],["f1","mk_vec_uint8_t",24]]]'
layout 'struct (unnamed struct at /tmp/path here/process.c:47:40)' '[32,8,[["f0","mk_opt_mk_vec_uint8_t",0]]]'
for ty in 'uint64_t[2305843009213693952]' 'int[0]' 'unknown'; do
    printf '%s' "$ty" >"$work/query"
    reject "unsupported table object type '$ty'" layout "$types" "$work/query"
done

# The exact assertion inputs for the baseline, observed and readback builds.
printf '\n' >"$work/empty"
printf '#include "local_output_observe.c"\n' >"$work/table.c"
printf '#include "local_submission_observe.c"\n' >"$work/observer.c"
"$OBJECT_LAYOUT" assertions "$types" "$work/empty" >"$work/plain"
"$OBJECT_LAYOUT" assertions "$types" "$work/table.c" "$work/empty" >"$work/observed"
"$OBJECT_LAYOUT" assertions "$types" "$work/table.c" "$work/observer.c" >"$work/readback"
(
    cd "$work"
    shasum -a 256 -c <<'HASHES'
a6768a656d9563cd61c7ca2995471fb11487cc91ce4fc74a328d8a9bac73d746  plain
e1ed8d6ee84b4bdfbe4cb6e9d02caa103c70ba3d65a269d29def4691d4d2b582  observed
7014ec8f221f911e65cbb2e77d2cae5c1dbfc0f64ffea8fcd554e73ed5dd2785  readback
HASHES
)

# A small Clang tree contains six definitions, two globals and a function.
# Keep the referenced global and preserve the source order.
tr -d '\n' >"$work/tree" <<'TREE'
[{"kind":"EnumDecl","inner":[
{"id":"a","kind":"EnumConstantDecl","name":"ROWS","type":{"qualType":"int"},"inner":[{"kind":"ConstantExpr","value":"35"}]},
{"id":"b","kind":"EnumConstantDecl","name":"LIMIT","type":{"qualType":"int"},"inner":[{"kind":"ConstantExpr","value":"80"}]},
{"id":"c","kind":"EnumConstantDecl","name":"MAX_BYTES","type":{"qualType":"int"},"inner":[{"kind":"ConstantExpr","value":"8"}]},
{"id":"d","kind":"EnumConstantDecl","name":"MAX_CHAIN","type":{"qualType":"int"},"inner":[{"kind":"ConstantExpr","value":"8"}]},
{"id":"e","kind":"EnumConstantDecl","name":"size","type":{"qualType":"int"},"inner":[{"kind":"ConstantExpr","value":"0"}]},
{"id":"f","kind":"EnumConstantDecl","name":"old_size","type":{"qualType":"int"},"inner":[{"kind":"ConstantExpr","value":"0"}]}]},
{"kind":"VarDecl","id":"obj","name":"value","type":{"qualType":"mk_s6"}},
{"kind":"FunctionDecl","name":"main","id":"fn","inner":[{"kind":"CompoundStmt","inner":[
{"kind":"DeclRefExpr","referencedDecl":{"kind":"EnumConstantDecl","name":"ROWS","id":"a"}},
{"kind":"MemberExpr","name":"f1","isArrow":false,"inner":[
{"kind":"DeclRefExpr","type":{"qualType":"mk_s6"},"referencedDecl":{"kind":"VarDecl","id":"obj"}}]}]}]},
{"kind":"VarDecl","id":"unused","type":{"qualType":"int"}}]
TREE
printf '["main"]' >"$work/names"
"$OBJECT_LAYOUT" select "$types" "$work/tree" "$work/names" "$here/constants.json" >"$work/out"
printf '%s' '[[1,2],{"functions":1,"globals":1,"reachable":1,"constants":6}]' >"$work/expected"
cmp "$work/out" "$work/expected"
bad_tree() {
    sed "$1" "$work/tree" >"$work/bad"
    reject "$2" select "$types" "$work/bad" "$work/names" "$here/constants.json"
}
bad_tree 's/"35"/"34"/' 'changed table constant ROWS'
bad_tree 's/"ROWS","id":"a"/"ROWS","id":"b"/' 'unknown or shadowed table constant'
bad_tree 's/"f1"/"f2"/' "unknown table field 'mk_s6'.f2"
bad_tree 's/"main"/"wrong"/' 'missing table function definition'
echo 'Matched three assertion sources, four layouts and declaration order. Rejected seven controls.'
