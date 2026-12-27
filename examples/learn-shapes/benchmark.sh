#!/bin/sh
# Check native ranking for each successive substitution in the same package.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd "$here/../.." && pwd)
. "$root/tools/bench/run.sh"
bench_init 0 "$@"

measure() {
    item=$1 arch=$2 limit=$3
    shift 3
    module=${item%%::*}
    out=$tmp/$module
    bench_learn "$package" "$out" "$item" "$module::preview" \
        --selection native --architecture "$arch" --max-error "$limit" "$@"
    bench_selection "$out/learn.json" "$item" "$arch" "$limit" > "$tmp/comparison"
    jq -c --argjson elapsed "$learned" --slurpfile c "$tmp/comparison" \
        '{fit:.,elapsed:$elapsed,comparison:$c[0]}' "$out/learn.json" >> "$tmp/results"
    jq -r '"\(.item) selected \(.model.family) at \(.attempts[.selected_attempt].native.candidate_ns) ns/call"' "$out/learn.json"
    package=$out
}
package=$here
measure samples::energy affine 0 --samples 128
measure network::influence affine 0 --samples 128
measure channels::brightest deep 0 --samples 1024
"$kamotsu" --package "$package" test --native
package=$here/../learn-recursive
measure history::score affine 0 --inputs "$package/histories.json"
measure window::drift affine 0 --samples 256
"$kamotsu" --package "$package" test --native
package=$here/../learn-tree
measure tree::score affine 0 --inputs "$package/trees.json"
"$kamotsu" --package "$package" test --native
package=$here/../learn
measure tone::exact auto 1
"$kamotsu" --package "$package" test --native
if [ -n "$report" ]; then
    jq -s --arg host "$(uname -srm)" '{
        host:$host,learn_command_ns:(map({key:.fit.as,value:.elapsed})|from_entries),
        fits:map(.fit),optimization_comparisons:(map(select(.comparison)|{key:.fit.item,value:.comparison})|from_entries)
    }' "$tmp/results" > "$report"
fi
