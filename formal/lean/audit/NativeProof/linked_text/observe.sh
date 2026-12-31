#!/usr/bin/env bash
# Read the actual linked store and obtain raw statements from the obligation
# generator. The input must be a fresh scratch directory owned by the caller.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
[[ $# -eq 1 && -d $1 ]] || exit 2
work=$(cd "$1" && pwd -P)
test ! -e "$work/Defs.lean"
export LC_ALL=C
. "$here/production/tools.sh"
production_makotoc
production_emitter
production_observer linked_store LINKED_STORE
production_observer execution EXECUTION_OBSERVER

# Every step reads the same Core: the theorem types, the executions and the C.
store=$root/examples/0.2/kvstore
production_library "$work/store-std"
awk '/^#\[err_only_on_alloc_failure\]$/ { marked = NR } /^pub fn get\(/ { found += marked == NR - 1 } END { exit found != 1 }' \
    "$store/src/kvstore.spec.mkt" || { echo 'missing get allocation guarantee' >&2; exit 1; }
"$MAKOTOC" emit-core --std "$work/store-std" "$store" > "$work/emitted"
printf %s "$(cat "$work/emitted")" > "$work/core.json"
"$CORE_EMIT_C" "$work/core.json" --release > "$work/process.c"
"$EXECUTION_OBSERVER" demo "$work/core.json" > "$work/traces.json"
"$LINKED_STORE" store "$work/core.json" "$work"

# Each changed program still typechecks. A weaker guard, a rank colliding
# with the empty case, an unchanged argument and a second self-call on the
# empty branch each invalidate the original descent.
mkdir "$work/store-changed"
while IFS='|' read -r before after <&3; do
    package=$work/store-changed/package
    rm -rf "$package"
    cp -R "$store" "$package"
    production_change "$store/src/kvstore.spec.mkt" "$before" "$after" > "$package/src/kvstore.spec.mkt"
    "$MAKOTOC" emit-core --std "$work/store-std" "$package" > "$work/store-changed/core"
    "$LINKED_STORE" refused "$work/store-changed/core"
done 3<<'EDITS'
r.depth < n.depth|r.depth <= n.depth
Some(n) => n.depth + 1|Some(n) => n.depth + 0
n.prev), n.rest)|n.prev), u)
None => m,|None => replay(m, u),
EDITS
"${LINKED_TEXT:?supply linked_text}" kvstore store-declarations "$work"
