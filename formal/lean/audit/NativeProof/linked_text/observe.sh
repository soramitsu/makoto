#!/usr/bin/env bash
# Read the actual linked store and obtain raw statements from Ukehi.
# The input must be a fresh scratch directory owned by the caller.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
[[ $# -ge 1 && $# -le 2 && -d $1 ]] || exit 2
work=$(cd "$1" && pwd -P)
shift
[[ $# == 0 || $1 == --release ]] || exit 2
test ! -e "$work/Defs.lean"
export LC_ALL=C
(cd "$root" && cargo build --locked --offline --message-format=json \
    -p makoto-front -p ukehi -p makoto-interp -p makoto-cgen "$@") > "$work/artifacts"
sh "$here/interpreter_driver.sh" --linked "$work/artifacts" "$here/kvstore_decrease.rs" "$work/observe"
"$work/observe" "$work" "$root/examples/0.2/kvstore/src/"*.mkt \
    "$root/std/collections/src/"*.mkt "$root/std/text/src/"*.mkt > "$work/Defs.lean"
"${LINKED_TEXT:?supply linked_text}" kvstore store-declarations "$work"
