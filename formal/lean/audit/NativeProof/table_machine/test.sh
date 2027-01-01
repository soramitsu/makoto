#!/usr/bin/env bash
# Compare all four full reports with those produced by the previous
# independent interpreter on the pinned Darwin direct-table fixture.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
if [[ $# != 1 ]]; then echo 'usage: bash table_machine/test.sh HISTORY' >&2; exit 2; fi
history=$(cd "$1" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/table-machine.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
readback=1 sanitize=0
. "$here/arena_inputs/observe.sh"
. "$here/arena_inputs/headers.sh"
. "$here/table_inputs/replay.sh"
. "$here/table_inputs/simulation.sh"
simulation_tools
check() {
    local name=$1 digest=$2
    shift 2
    bash "$here/local_c_preservation.sh" --history "$history" "$@" > "$work/$name.json"
    (cd "$work"; printf '%s  %s.json\n' "$digest" "$name" | shasum -a 256 -c -)
}
check plain 45cefae063df71cd8a9eab93300dc156cb865233921eff84049bd3f379f209f0
check reverse eaef93a5189d07c1a6c5e8982a5288ca2d8edd470794eb684c9496c84645a4bb --reverse --sanitize
check reuse 390ed7ae5478e8c52001c464d91290c2aa62d4f62b1a89ac2242f0fb1787ba24 --reuse
check both 03954ccafdd2c3d66d8478ef25815d0cc7ecb7874261da2bc0864a1b2c394b44 --reuse --reverse --sanitize

mkdir "$work/bad"
cp "$history"/{table_cases.json,payload_owners.json,process.c} "$work/bad/"
printf '\n' >> "$work/bad/process.c"
rc=0
bash "$here/local_c_preservation.sh" --history "$work/bad" > "$work/out" 2> "$work/err" || rc=$?
[[ $rc == 1 && ! -s $work/out ]] || exit 1
echo 'Rejected a changed production process before simulation.'
