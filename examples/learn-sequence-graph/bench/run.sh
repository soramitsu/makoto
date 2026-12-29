#!/bin/sh
set -eu
root=$(CDPATH='' cd "$origin/../.." && pwd -P)
examples=$root/examples
here=$examples/learn-sequence-graph/bench
. "$root/tools/bench/run.sh"

bench_flags=
item=flow::incoming
target=flow::amounts
width=1
bridge=$examples/learn-stream-graph
case ${origin##*/} in
    learn-sequence-graph) kind=0; length=sequence; bench_flags=--all-inputs; bridge=$examples/learn-length-graph ;;
    learn-stream-graph) kind=1; length=stream; bench_flags=--all-inputs ;;
    learn-stop-graph) kind=2; length=stop; bench_flags=--all-inputs ;;
    learn-predicate-graph) kind=3; length=predicate; bench_flags=--all-success ;;
    learn-fusion) kind=4; length=predicate; width=2; bench_flags='--finite --all-success'; bridge=$origin ;;
    learn-sequence-switch) kind=5; length=sequence; item=handoff::play; target=handoff::preview; bridge=$origin ;;
    learn-nested-fusion) kind=6; bench_flags='--perfect --reserve-only --failures' ;;
    learn-dependent-fusion) kind=7; bench_flags='--flat --failures' ;;
    learn-allocations) kind=9; item=retry::bulk; target=retry::small; bridge=$origin ;;
    *) exit 2 ;;
esac
bench_init 16 "$@"
[ "$((perfect + reserve_only))" -le 1 ] && [ "$((all_success + finite))" -le 1 ] || bench_bad_option
if [ "$reserve_only" -eq 1 ]; then failures=1; fi
if [ "$flat" -eq 1 ]; then kind=8; fi
if [ "$kind" -ge 6 ] && [ "$kind" -lt 9 ]; then
    item=pairs::split
    target=pairs::joined
    bridge=$examples/learn-nested-fusion
fi
source=$tmp/source
out=$tmp/fitted
mkdir "$source"
cp -R "$origin/src" "$origin/Kamotsu.toml" "$source/"
bench_build "$here/src"
# The Makoto driver writes each transformed module into the disposable copy.
# The second digit 3 selects source generation. The first selects the edit.
variant_source() {
    if [ "$kind" -eq 4 ] && [ "$all_success" -eq 1 ]; then
        "$driver" 03 "$origin/src/flow.mkt" > "$source/src/flow.mkt"
    fi
    if [ "$kind" -lt 6 ] || [ "$kind" -eq 9 ]; then return; fi
    code=$source/src/pairs.mkt
    if [ "$perfect" -eq 1 ]; then
        "$driver" 13 "$origin/src/pairs.mkt" > "$code"
    elif [ "$reserve_only" -eq 1 ]; then
        "$driver" 23 "$origin/src/pairs.mkt" > "$code"
    elif [ "$flat" -eq 1 ]; then
        "$driver" 33 "$origin/src/pairs.mkt" > "$code"
        "$driver" 43 "$origin/src/pairs.spec.mkt" > "$source/src/pairs.spec.mkt"
    fi
    if [ "$failures" -eq 1 ]; then
        edit=53
        if [ "$kind" -ne 6 ]; then edit=63; fi
        "$driver" "$edit" "$code" > "$tmp/reserve"
        mv "$tmp/reserve" "$code"
    fi
}
variant_source
domain=$origin/domain.json
fit=$out/learn.json
if [ "$kind" -lt 6 ]; then
    scope=$domain
    if [ "$all_inputs" -eq 1 ] || { [ "$kind" -eq 4 ] && [ "$finite" -eq 0 ]; }; then scope=all; fi
    if [ "$all_success" -eq 1 ]; then scope=all-success; fi
    bench_learn "$source" "$out" "$item" "$target" --architecture gnn --hops 1 --hidden-width "$width" \
        --inputs "$origin/inputs.json" --output-length "$length" --max-error 0 \
        --selection native --prove-equivalent "$scope"
    bench_selection "$fit" "$item" gnn 0 > /dev/null
    record=fit
    duration=learn_command_ns
else
    scope=all
    if [ "$kind" -eq 9 ]; then scope=$domain; else domain=/dev/null; fi
    start=$("$clock")
    "$kamotsu" --package "$source" learn --compare --item "$item" --as "$target" \
        --prove-equivalent "$scope" --out "$out"
    end=$("$clock")
    learned=$((end - start))
    [ "$learned" -gt 0 ]
    cmp "$source/Kamotsu.toml" "$out/Kamotsu.toml"
    for file in "$source/src/"*.mkt; do cmp "$file" "$out/src/${file##*/}"; done
    jq -e --argjson kind "$kind" --argjson failures "$([ "$failures" -eq 1 ] && echo true || echo false)" \
        --argjson reserve "$([ "$reserve_only" -eq 1 ] && echo true || echo false)" \
        --argjson perfect "$([ "$perfect" -eq 1 ] && echo true || echo false)" \
        --slurpfile domain "$domain" -f "$here/compare.jq" "$fit" > "$tmp/checks.json"
    record=comparison
    duration=compare_command_ns
fi
bench_replay "$out"
"$kamotsu" --package "$out" test --native
if [ "$kind" -lt 6 ]; then
    # jq decodes the fixtures. Makoto recomputes the lengths of all training
    # and domain rows and evaluates predicate trees on the entire byte cube.
    jq -cS --argjson kind "$kind" --slurpfile domain "$domain" \
        --slurpfile training "$origin/inputs.json" -f "$here/domain.jq" "$fit" > "$tmp/records.json"
    "$driver" "${kind}2" "$tmp/records.json" > "$tmp/counts.json"
    jq -e --argjson kind "$kind" --arg scope "$scope" --arg length "$length" \
        --slurpfile records "$tmp/records.json" --slurpfile counts "$tmp/counts.json" \
        --slurpfile domain "$domain" -f "$here/checks.jq" "$fit" > "$tmp/checks.json"
fi

# Keep the original private batch ABI and allocation hooks. Resolve symbols
# from the new Core and check the return carriers before compiling the bridge.
"$makotoc" emit-core "$out" > "$tmp/core.json"
core_id() {
    jq -er --arg fn "$1" '[.fns | to_entries[] |
        select((.value.name.module + "::" + .value.name.name) == $fn) | .key] |
        if length == 1 then .[0] else error("missing Core entry " + $fn) end' "$tmp/core.json"
}
a=$(core_id "$item")
b=$(core_id "$target")
case $kind in
    4) ret='{"Vec":{"Array":[{"Int":"U8"},2]}}' ;;
    5) ret='{"Vec":{"Array":[{"Int":"U8"},3]}}' ;;
    9) ret=$(jq -ce ".fns[$a].ret" "$tmp/core.json") ;;
    *) ret='{"Vec":{"Int":"U8"}}' ;;
esac
jq -e --argjson ret "$ret" ".fns[$a].ret == \$ret and .fns[$b].ret == \$ret" "$tmp/core.json" >/dev/null
{
    printf '#ifndef __APPLE__\n#define _POSIX_C_SOURCE 200809L\n#endif\n'
    if [ "$kind" -eq 9 ] || [ "$failures" -eq 1 ]; then cat "$bridge/failure.h"; fi
    "$makotoc" emit-c --release "$out"
    printf '\n'
    cat "$bridge/bench.c" "$here/bridge.c"
} > "$tmp/bench.c"
case $kind in
    9) tag=$(jq -er ".fns[$a].ret.Enum" "$tmp/core.json"); set -- "-DBULK=mk_fn$a" "-DSMALL=mk_fn$b" "-DRESULT=mk_e$tag" ;;
    6|7|8) set -- "-DSPLIT=mk_fn$a" "-DJOINED=mk_fn$b" ;;
    *) set -- "-DTEACHER=mk_fn$a" "-DPREVIEW=mk_fn$b" ;;
esac
shared=-shared
lib=$tmp/batch.so
if [ "$(uname -s)" = Darwin ]; then shared=-dynamiclib; lib=$tmp/batch.dylib; fi
clang -O3 -std=c11 -fPIC "$shared" "-DKIND=$kind" "$@" "$tmp/bench.c" -o "$lib"
clang -std=c11 "$here/main.c" "$lib" -o "$tmp/time"
"$driver" "$kind$failures" > "$tmp/batches"
"$clock" order "$trials" > "$tmp/order.json"
jq -r 'join(",")' "$tmp/order.json" > "$tmp/order.csv"
"$tmp/time" "$(jq -r 'join("")' "$tmp/order.json")" < "$tmp/batches" > "$tmp/times"
while IFS="$(printf '\t')" read -r metadata items batches pairs; do
    printf '%s\n' "$pairs" > "$tmp/pairs.csv"
    "$clock" summary "$items" "@$tmp/order.csv" "@$tmp/pairs.csv" > "$tmp/summary"
    jq -c --argjson metadata "$metadata" --argjson batches "$batches" \
        '. + $metadata + (if $batches > 1 then {clock_batches:$batches} else {} end)' "$tmp/summary"
done < "$tmp/times" > "$tmp/rows"
jq -se 'if length > 0 then . else error("no workloads") end' "$tmp/rows" > "$tmp/workloads"
jq -r 'def short: . * 1000 | round / 1000;
    .[] | "\(.name)   \(.exact_ns_per_item|short) → \(.learned_ns_per_item|short) ns/item   \(.median_paired_speedup|short)×   \(.learned_wins)/\(.first_side|length) wins"' "$tmp/workloads"
if [ -n "$report" ]; then
    jq --arg record "$record" --arg duration "$duration" --slurpfile fit "$fit" \
        --argjson learned "$learned" --argjson replay "$replay" --slurpfile workloads "$tmp/workloads" \
        --arg host "$(uname -srm)" --arg compiler "$(clang --version | head -n 1)" --arg shared "$shared" \
        '. + {host:$host, compiler:$compiler, flags:["-O3","-std=c11","-fPIC",$shared],
              ($record):$fit[0], ($duration):$learned, equivalence_replay_ns:$replay, workloads:$workloads[0]}' \
        "$tmp/checks.json" > "$tmp/report.json"
    cat "$tmp/report.json" > "$report"
fi
