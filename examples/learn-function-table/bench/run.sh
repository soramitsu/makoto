#!/bin/sh
# Host orchestration only. The Makoto executable links the freshly fitted
# library and owns the oracle, workloads, sampling, checks and statistics.
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
examples=$(dirname "$(dirname "$here")")
fixture=$1
shift
case $fixture in
    table)  kind=t; package=graphtable; extra='' ;;
    custom) kind=c; package=flowindex; extra=' [--all-inputs]' ;;
    graph)  kind=g; package=graphduration; extra=' [--all-inputs | --failures]' ;;
    periodic) kind=p; package=graphperiod; extra=' [--all-inputs]' ;;
    *) exit 2 ;;
esac
usage() {
    echo "usage: benchmark.sh [--kamotsu PATH] [--makotoc PATH] [--trials EVEN] [--report FILE]$extra"
}
bad_args() { usage >&2; exit 2; }
kamotsu=kamotsu
makotoc=makotoc
trials=16
report=
mode=d
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --kamotsu|--makotoc|--report|--trials)
            [ -n "${2:-}" ] || bad_args
            case $1 in
                --kamotsu) kamotsu=$2 ;;
                --makotoc) makotoc=$2 ;;
                --report) report=$2 ;;
                --trials) trials=$2 ;;
            esac
            shift ;;
        --all-inputs) [ "$kind" != t ] && [ "$mode" = d ] || bad_args; mode=a ;;
        --failures) [ "$kind" = g ] && [ "$mode" = d ] || bad_args; mode=f ;;
        *) bad_args ;;
    esac
    shift
done
case $trials in *[!0-9]*|??????*|*[13579]) bad_args ;; esac
[ "$trials" -ge 2 ] && [ "$trials" -le 65536 ] || bad_args
command -v jq >/dev/null || { echo "benchmark.sh requires jq" >&2; exit 1; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/graph-bench.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/clock"
cp -R "$here/clock/src" "$here/clock/Kamotsu.toml" "$tmp/clock/"
"$kamotsu" --package "$tmp/clock" build
exe=
case $(uname -s) in
    MINGW*|MSYS*|CYGWIN*)
        exe=.exe
        MAKOTO_LEARN_WINDOWS_CC=$(cygpath -m -- "$examples/../toolchain/host/windows/cc")
        export MAKOTO_LEARN_WINDOWS_CC ;;
esac
clock=$tmp/clock/target/debug/steady_clock$exe
source=$tmp/teacher
out=$tmp/fitted
if [ "$kind" = t ]; then
    mkdir "$tmp/fixture"
    cp -R "$here/../fixture/src" "$here/../fixture/Kamotsu.toml" "$tmp/fixture/"
    "$kamotsu" --package "$tmp/fixture" build
    "$tmp/fixture/target/debug/graph_fixture$exe" "$source" "$examples/learn-function-graph"
else
    origin=$examples/learn-function-graph
    if [ "$kind" = c ]; then origin=$examples/learn-custom-stop; fi
    if [ "$kind" = p ]; then origin=$examples/learn-generalize-graph; fi
    mkdir "$source"
    cp -R "$origin/src" "$origin/Kamotsu.toml" "$origin/"*.json "$source/"
fi
scope=$source/domain.json
case $mode in a) scope=all ;; f) scope=$source/failures.json ;; esac
fit() {
    "$kamotsu" --package "$source" learn --item flow::incoming --as flow::amounts \
        --architecture gnn --hops 1 --hidden-width 1 --inputs "$source/inputs.json" \
        --max-error 0 --prove-equivalent "$scope" "$@"
}
if [ "$kind" = t ]; then
    if fit --output-length generalize --out "$tmp/rejected" >"$tmp/control" 2>&1 ||
       [ -e "$tmp/rejected" ] || ! grep -q 'no graph model fits' "$tmp/control"; then
        cat "$tmp/control" >&2
        echo "expected the symbolic-only fit to fail without publication" >&2
        exit 1
    fi
fi
set -- --output-length function
if [ "$kind" = c ]; then set -- --output-length predicate --stop-predicate flow::halt; fi
if [ "$kind" = p ]; then set -- --output-length generalize; fi
start=$("$clock")
fit "$@" --optimize latency --selection native --out "$out"
end=$("$clock")
learned=$((end - start))
cmp "$source/Kamotsu.toml" "$out/Kamotsu.toml"
for path in "$source/src/"*.mkt; do
    generated=$out/src/$(basename "$path")
    if [ "$path" = "$source/src/flow.mkt" ]; then
        if cmp -s "$path" "$generated"; then echo "unchanged flow body" >&2; exit 1; fi
    else
        cmp "$path" "$generated"
    fi
done
start=$("$clock")
"$kamotsu" --package "$out" learn --check-equivalence
end=$("$clock")
replay=$((end - start))
[ "$learned" -gt 0 ] && [ "$replay" -gt 0 ] || exit 1
"$kamotsu" --package "$out" test --native
"$makotoc" emit-core "$out" > "$tmp/core.json"
jq -e '[.fns[] | select(.name.module == "flow" and .ret == {"Vec":{"Int":"U8"}}) |
    .name.name] | (index("incoming") != null and index("amounts") != null)' "$tmp/core.json" >/dev/null
# The Windows build of jq writes CRLF by default. Keep the reports in LF
# for readers that compare JSON values one line at a time.
jq ${exe:+-b} -cS . "$out/learn.json" > "$tmp/fit.json"

mkdir "$tmp/bench"
cp -R "$here/src" "$here/Kotowari.toml" "$tmp/bench/"
mkdir "$tmp/ranking"
cp -R "$examples/../tools/bench/ranking/src" "$examples/../tools/bench/ranking/Kamotsu.toml" "$tmp/ranking/"
sed -e 's|^ranking = .*|ranking = { path = "../ranking" }|' -e "s|^graphduration = .*|$package = { path = \"../fitted\" }|" "$here/Kamotsu.toml" > "$tmp/bench/Kamotsu.toml"
echo "Building the Makoto benchmark with the fitted library."
if ! "$kamotsu" --package "$tmp/bench" build --release --native-proofs --unreviewed >"$tmp/build.log" 2>&1; then
    cat "$tmp/build.log" >&2
    exit 1
fi
grep 'replay accepted evidence for all' "$tmp/build.log" || true
release=$tmp/bench/target/release
if [ ! -d "$release" ]; then
    # Windows publishes a pointer. Require its complete contents, including
    # the one newline, before using the generation for both files.
    [ -f "$release" ] && IFS= read -r generation < "$release" || generation=
    case $generation in *[!0123456789abcdef]*) generation= ;; esac
    if [ "${#generation}" != 64 ] || ! printf '%s\n' "$generation" | cmp -s - "$release"; then
        echo "benchmark.sh: invalid target/release generation digest" >&2
        exit 1
    fi
    release=$tmp/bench/target/releases/$generation
    exe=.exe
fi
"$release/graph_bench$exe" "$kind$mode" "$trials" "$tmp/fit.json" > "$tmp/samples.json"
jq -r 'def short: . * 1000 | round / 1000;
    .workloads[] | "\(.name)   \(.exact_ns_per_item | short) → \(.learned_ns_per_item | short) ns/item   \(.median_paired_speedup | short)×   \(.learned_wins)/\(.first_side | length) wins"' "$tmp/samples.json"
if [ -n "$report" ]; then
    jq ${exe:+-b} --slurpfile fit "$tmp/fit.json" --slurpfile release "$release/graph_bench.ofuda" \
        --arg host "$(uname -srm)" --arg kind "$kind" --argjson learned "$learned" --argjson replay "$replay" \
        '$release[0].codegen as $codegen |
         . + {host:$host, compiler:$codegen.tools.cc.version, recipe:$codegen.recipe,
              flags:["-std=c11","-O3"], fit:$fit[0], learn_command_ns:$learned,
              equivalence_replay_ns:$replay} +
         (if $kind == "t" then {symbolic_fit_refused:true} else {} end)' \
        "$tmp/samples.json" > "$tmp/report.json"
    cat "$tmp/report.json" > "$report"
fi
