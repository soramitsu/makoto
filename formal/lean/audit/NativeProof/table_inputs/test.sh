#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/table-inputs.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
build_capture_tool table_inputs TABLE_INPUTS
cd "$work"
reject() {
    local rc=0
    "$TABLE_INPUTS" "$@" > out 2> err || rc=$?
    [[ $rc == 1 && ! -s out && -s err ]]
}
printf '%s' '{"inner":[{"inner":[0,{"kind":"ReturnStmt"}]}]}' > source
"$TABLE_INPUTS" declarations source > decls
printf '%s' '[["f",["int",[]],2,3,0,1],["g",["int",[]],4,5,0,0]]' > projected
printf '%s' '[["f"],[],[],[0]]' > graph
[[ $("$TABLE_INPUTS" bodies decls projected graph) == '[{"kind":"ReturnStmt"}]' ]] || exit 1
printf '[7]' > typed
printf '[7,8]' > pair
printf '%s' '[["f","f"],[],[],[0,1]]' > bad-names
printf '%s' '[["f"],[],[],[0,0]]' > bad-index
printf '%s' '[["f"],[],[],[2]]' > outside
reject declarations projected
reject bodies decls projected outside
reject assemble projected graph pair
reject assemble projected bad-names pair
reject assemble projected bad-index pair
[[ ! -e probes ]] || exit 1
[[ $("$TABLE_INPUTS" assemble projected graph typed) == '[["f",["int",[]],2,3,7,true],["g",["int",[]],4,5,null,false]]' ]] || exit 1
[[ $(cat probes) == '[["f",[],2,true],["g",[],4,false]]' ]] || exit 1
reject assemble projected graph typed
echo 'Checked declaration and reachability projections. Rejected six invalid inputs.'
