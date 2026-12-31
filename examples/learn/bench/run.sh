#!/bin/sh
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd)
. "$root/tools/bench/run.sh"
here=$root/examples/$1
shift
bench_init 40 "$@"

fit() {
    item=$1 target=$2
    shift 2
    out=$tmp/${target%%::*}
    bench_learn "$package" "$out" "$item" "$target" "$@"
    jq -c --argjson elapsed "$learned" '{fit:.,elapsed:$elapsed}' "$out/learn.json" >> "$tmp/fits"
    package=$out
}

reject() {
    bad=$tmp/reject-$1
    mkdir "$bad"
    cp -R "$here/src" "$here/Kamotsu.toml" "$bad/"
    sed "$3" "$here/src/$1.mkt" > "$bad/src/$1.mkt"
    if "$kamotsu" --package "$bad" check > "$tmp/control" 2>&1 ||
       ! grep "$1::$2#.*postcondition" "$tmp/control" >/dev/null; then
        cat "$tmp/control" >&2
        exit 1
    fi
}

package=$here
fit tone::exact tone::preview --max-error 1
fit search::binary_search search::lookup --keys "$here/keys.json"
reject tone preview 's|    exact(x)|    (x / 260) as u8|'
reject search lookup 's|    binary_search(&data, target)|    None|'
"$kamotsu" --package "$package" test --native
bench_build "$root/examples/learn/bench/src"
{
    printf "#ifndef __APPLE__\n#define _POSIX_C_SOURCE 200809L\n#endif\n"
    "$makotoc" emit-c --library --release "$package"
    printf '\n'
    cat "$here/bench.c" "$root/examples/learn/bench/batches.c"
} > "$tmp/batches.c"
clang -std=c11 -O3 "$tmp/batches.c" -o "$tmp/batches"
"$clock" order "$trials" > "$tmp/order"
jq -r 'join(",")' "$tmp/order" > "$tmp/first"
echo "$trials" > "$tmp/input"
jq -r '.[]' "$tmp/order" >> "$tmp/input"
"$driver" 0 >> "$tmp/input"
"$tmp/batches" < "$tmp/input" > "$tmp/times"

result() {
    read -r worst _ times
    [ "$worst" -le "$3" ] || { echo "$1 maximum error $worst exceeds $3" >&2; exit 1; }
    if [ "$3" = 1 ] && [ "$worst" = 0 ]; then
        echo "Expected a distinct tone preview" >&2
        exit 1
    fi
    printf '%s\n' "$times" > "$tmp/pairs"
    "$clock" summary "$2" "@$tmp/first" "@$tmp/pairs" > "$tmp/summary"
    jq -c --arg name "$1" '. + {name:$name}' "$tmp/summary" >> "$tmp/workloads"
}
{
    result '16-bit → 8-bit' 1048576 1
    result 'Spacing 1000, 0% misses' 32768 0
    result 'Spacing 1000, 25% misses' 32768 0
    result 'Spacing 1100, 25% misses' 32768 0
    result 'Spacing 1000, 100% misses' 32768 0
} < "$tmp/times"
jq -r 'def short: . * 1000 | round / 1000;
    "\(.name)   \(.exact_ns_per_item|short) → \(.learned_ns_per_item|short) ns/item   \(.median_paired_speedup|short)×"' "$tmp/workloads"
if [ -n "$report" ]; then
    jq -s --arg host "$(uname -srm)" --arg compiler "$(clang --version | head -1)" \
        --slurpfile workloads "$tmp/workloads" '{
        host:$host,compiler:$compiler,learn_command_ns:(map({key:.fit.as,value:.elapsed})|from_entries),
        fits:map(.fit),workloads:$workloads
    }' "$tmp/fits" > "$report"
fi
