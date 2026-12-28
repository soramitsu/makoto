#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/memory-walk.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${MEMORY_WALK:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    MEMORY_WALK=$work/target/debug/memory_walk
fi
reject() {
    local rc=0 reason=$1
    shift
    "$MEMORY_WALK" "$@" >"$work/out" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
    grep -Fxq "$reason" "$work/error"
}

# Visit nested arguments and both arms, count repeated calls and stop on
# cycles. The dead function is deliberately outside this reachability check.
tr -d '\n' >"$work/graph" <<'JSON'
[["main",[],["CompoundStmt",["IfStmt",["call","mk_test"],["call","printf",["call","mk_test"]],["call","exit",1]]],[]],
["mk_test",[],["CompoundStmt",["call","main"]],[["char","key"]]],
["dead",[],["call","unknown"],[]]]
JSON
"$MEMORY_WALK" closure "$work/graph" >"$work/out"
printf '%s' '[["main","mk_test"],[["main","mk_test",2],["main","printf",1],["main","exit",1],["mk_test","main",1]],1,[0,1]]' >"$work/expected"
cmp "$work/out" "$work/expected"
sed 's/"printf"/"unknown"/' "$work/graph" >"$work/bad"
reject 'unreviewed external operation unknown' closure "$work/bad"

# Keep the typed load, remove just the observable marker, and unwrap the
# branch decision. Reject nested assignments in the discarded operand.
tr -d '\n' >"$work/read" <<'JSON'
[["main",[],
["CompoundStmt",["call","local_sample",3,["&","x"],["sizeof","x"]],["ReturnStmt",["call","local_guard",1,["!",["!","x"]]]]],
[],["CompoundStmt",["ReturnStmt",["load","int","int","x"]]],true],
["local_sample",[],["CompoundStmt"],[],null,true],
["local_guard",[],["CompoundStmt"],[],null,true]]
JSON
"$MEMORY_WALK" project "$work/read" "$here/probes.json" >"$work/out"
printf '%s' '[["main",["CompoundStmt",["ReturnStmt","x"]],["CompoundStmt",["ReturnStmt",["load","int","int","x"]]]]]' >"$work/expected"
cmp "$work/out" "$work/expected"
sed 's/"\&"/"++"/' "$work/read" >"$work/bad"
reject 'unsupported erased operand' project "$work/bad" "$here/probes.json"
reject "memory site mismatch: missing Counter({('capture_field', 'memcpy'): 1, ('input', 'memcpy'): 1, ('check_bytes', 'memcmp'): 1, ('checked_release', 'release'): 1, ('release', 'free'): 1, ('mk_heap_free', 'checked_release'): 1, ('mk_heap_realloc', 'checked_release'): 1, ('mk_heap_realloc', 'memcpy'): 1, ('mk_fn32', 'memmove'): 1, ('main', 'memcmp'): 1}), extra Counter()" \
    system "$work/graph" "$work/graph" "$here/probes.json" "$here/moves.jsonl"
echo 'Matched the call closure and typed projection. Rejected three malformed inputs.'
