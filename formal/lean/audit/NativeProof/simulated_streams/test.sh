#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/simulated-streams.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${SIMULATED_STREAMS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    SIMULATED_STREAMS=$work/target/debug/simulated_streams
fi

reject() {
    local rc=0
    "$SIMULATED_STREAMS" "$@" >"$work/out" 2>"$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/out"
}

# A starts first. P completes first. Open and close are not writes.
printf 'w\000P\000\000p\000A\002\000hep\000P\002\000x\nc\000P\000\000b\000A\001\000\n' >"$work/calls"
printf '%s' '["Px\nAhe\n","AAPPA"]' >"$work/writes"
"$SIMULATED_STREAMS" writes "$work/calls" >"$work/out"
cmp "$work/writes" "$work/out"
printf 'w\004P\000\000p\003A\002\000heo\003A\002\000hep\004P\002\000x\nc\004P\000\000b\003A\001\000\n' >"$work/observed"
"$SIMULATED_STREAMS" normalize "$work/observed" >"$work/out"
cmp "$work/calls" "$work/out"
printf 'w\000P\000\000p\000A\001\000yp\000P\002\000y\nc\000P\000\000b\000A\001\000\n' >"$work/other"
test "$("$SIMULATED_STREAMS" compare "$work/calls" "$work/other")" = 5
printf 'o\003A\002\000h' >"$work/short"
reject normalize "$work/short"
for fragment in 'w\000R\000\000' 'a\000P\000\000' 'w\000P\000\000'; do
    printf '%b' "$fragment" >"$work/short"
    reject compare "$work/calls" "$work/short"
done
printf 'one\r\n\ntwo\n' >"$work/raw"
test "$("$SIMULATED_STREAMS" lines "$work/raw")" = '["one","","two"]'
printf '\377' >"$work/raw"
reject lines "$work/raw"
printf 'p\000A\002\000he' >"$work/calls"
reject writes "$work/calls"
grep -Fqx 'pending output after final flush' "$work/err"
printf 'p\000A\002\000x' >"$work/calls"
reject writes "$work/calls"

plan='{"lookup":[],"limits":[[1]],"limit_order":[],"timeline":[],"predicate":[],"predicate_positions":[1,2],"phases":[[1]],"markers":[1,2]}'
printf '%s' "$plan" >"$work/plan"
printf '%s' "${plan%?}"',"calls":[[1,2]],"cleanup":[[3]],"fields":[[1]],"guards":[[1,2]],"transfers":[[]],"locals":[[1]],"raw_searches":[1],"lookup_lines":[1,2],"shared":[1,2]}' >"$work/data"
printf '%s' '{"calls":1,"arena_events":3,"descriptors":1,"searches":1,"lookups":2,"predicates":2,"guards":2,"limits":1,"transfers":0,"locals":1,"shared":3}' >"$work/summary"
"$SIMULATED_STREAMS" summary "$work/plan" "$work/data" >"$work/out"
cmp "$work/summary" "$work/out"
printf '%s' "${plan%?}"',"lookup":[]}' >"$work/bad"
reject summary "$work/bad" "$work/data"
printf '%s' "${plan%\"markers\"*}"'"markers":[2,1]}' >"$work/bad"
reject summary "$work/bad" "$work/data"
grep -Fqx 'wrong simulated markers' "$work/err"
echo 'Matched primitive, byte and line order and coverage. Rejected nine malformed or changed inputs.'
