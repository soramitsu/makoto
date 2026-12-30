#!/bin/sh
# Execute synthetic bodies and compare every path, tree and refusal with the
# answers of the retired Python evaluator. Needs jq and Z3 5.5.0, which
# also gave those answers. The controls of the retail run come from
# sail_packets, the second argument or a build of its own.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# sh can end with status 0 at an unset variable. Only a complete run
# sets the marker.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$tmp/body_execution
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/body_execution
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
if [ "$#" -lt 2 ]; then
    mkdir "$tmp/packets"
    cp -R "$here/../sail_packets/src" "$here/../sail_packets/Kamotsu.toml" "$tmp/packets/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/packets" build >&2
    packets=$tmp/packets/target/debug/sail_packets
else
    packets=$(CDPATH='' cd -- "$(dirname "$2")" && pwd)/$(basename "$2")
fi
fixtures=$here/fixtures
cd "$tmp"
run() { sh "$here/run.sh" "$bin" "$@"; }

run states "$fixtures/jobs.json" >out
jq -e '.[0] | type == "string" and . != ""' out >/dev/null
jq -c '.[1][]' out >got
jq -c '.[]' "$fixtures/states.json" >want
diff want got >&2
jobs=$(wc -l <want | tr -d ' ')
refused=$(grep -c '^"' want)

run expressions "$fixtures/expressions.json" >out
jq -c '.[]' out >got
jq -c '.[]' "$fixtures/trees.json" >want
diff want got >&2
trees=$(wc -l <want | tr -d ' ')

# The C side alone, with the statements that each path fetches. Six more
# bodies stop at values without a definition, end early or branch too often.
jq -c '[.[] | [.[0], .[1], .[2][1]]] + $more[0].jobs' --slurpfile more "$fixtures/traces.json" \
    "$fixtures/jobs.json" >request
run traces request >out
jq -c '.[]' out >got
jq -c '.answers[]' "$fixtures/traces.json" >want
diff want got >&2
traces=$(wc -l <want | tr -d ' ')

# Three routines with five requests. One row appears twice.
jq -c '.[0:3]' "$here/../decode_programs/targets.json" >routines
run effects "$fixtures/requests.json" routines >out
jq -c '.[]' out >got
jq -c '.[]' "$fixtures/effects.json" >want
diff want got >&2

# Memory routines and their helpers. The sources are short, but they reach
# every wrapper, both descriptor kinds and the alignment profile.
memory=$fixtures/memory.json
compare() {
    run "$1" request >out
    jq -cS "$2" out >got
    jq -cS ".$1 | $2" "$fixtures/memory_answers.json" >want
    diff want got >&2
    count=$(($(wc -l <want)))
}
jq -c '.projections' "$memory" >request
compare projections '.[][]'
projected=$count
jq -c '[.sources, .partitions]' "$memory" >request
compare partitions '.[][]'
transfers=$count
"$packets" profile 20069980 >packet
"$packets" controls packet >report
jq -ce '.initial' report >initial
jq -c --slurpfile initial initial '[.sources, .profiles, $initial[0]]' "$memory" >request
compare profiles '.[]'
profiles=$count
# The profile holds for the controls that the packet program writes.
for change in '.EL = 1' '.nRW = 1' '.SM = 1' '.HCR_EL2 = 0' '.HCR_EL2 += 1' '.SCR_EL3 = 1280' \
    '.SCTLR_EL1 += 2' '.SCTLR_EL1 -= 1' '.SCTLR_EL1 = 0' \
    'del(.EL)' 'del(.nRW)' 'del(.SM)' 'del(.HCR_EL2)' 'del(.SCR_EL3)' 'del(.SCTLR_EL1)' '.EL = "0"'; do
    jq -c --slurpfile initial initial "[.sources, [null], (\$initial[0] | $change)]" "$memory" >request
    run profiles request >out
    test "$(jq -c . out)" = '["unexpected retail alignment profile"]'
done
jq -c '.sources as $s | [.definitions[] | [., $s[.]]]' "$memory" >request
compare definitions '.[]'

# Without folding, undefined_int assigns zero to its target.
jq -c '[["execute_aarch64_instrs_branch_conditional_cond"] as [$name]
    | [2,[3],["function \($name) (n) = { X_set(n, 64) = 0 }",
              "unit z\($name)(int64_t zn) { sail_int zx; undefined_int(&zx, UNIT); zX_set(zn, 64, zx); return UNIT; }"],
       true,[]]]' -n >undefined
test "$(run states undefined | jq -c '.[1][0]')" = '"unknown C primitive undefined_int"'
test "$(run states-nofold undefined | jq -c '.[1][0][1]')" = '[]'

refuse() {
    code=0
    run "$@" >out 2>err || code=$?
    test "$code" = "$want" && test ! -s out
}
want=1
jq -c '.[1] |= map(select(.[4] != 2))' "$fixtures/requests.json" >bad
refuse effects bad routines
grep -qx 'body_execution: execution body was never reached' err
jq -c '.[0][0][1][1] |= sub("X_set"; "V_set")' "$fixtures/requests.json" >bad
refuse effects bad routines
grep -qx 'body_execution: different effects X_set V_set' err
jq -c '.[0] |= reverse' "$fixtures/requests.json" >bad
refuse effects bad routines
refuse effects "$fixtures/requests.json"
refuse trace "$fixtures/jobs.json"
# A coordinated edit must pass the plain comparison first.
jq -c '[.projections[1] | .[3] = true]' "$memory" >bad
refuse projections bad
grep -qx 'body_execution: different V_read argument 0 31 5' err
jq -c '[.projections[0] | .[0] = 23]' "$memory" >bad
run projections bad >out
jq -e '.[0] | unique == ["wrong execution routine"]' out >/dev/null
jq -c '[(.sources | del(.Mem_set)), .partitions]' "$memory" >bad
refuse partitions bad
jq -c --slurpfile initial initial '[(.sources | del(.NewAccDesc)), .profiles, $initial[0]]' "$memory" >bad
refuse profiles bad
jq -c '[.sources, .profiles]' "$memory" >bad
refuse profiles bad
for text in '[' '{}' '[[2,[3],["",""],true]]' '[[0,[3],["",""],true,[]]]' '[[36,[3],["",""],true,[]]]'; do
    printf '%s' "$text" >bad
    refuse states bad
done
echo "Compared $jobs jobs, $refused of them refusals, $trees sets of trees, $traces traced bodies and five requests."
echo "Compared $projected memory requests, $transfers transfers and $profiles alignment profiles."
finished=yes
