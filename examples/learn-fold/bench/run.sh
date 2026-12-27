# Each benchmark.sh sets root and name before sourcing this file. Keep
# generated files, compiler state and release artifacts private to this run.
bench=$root/examples/learn-fold/bench
. "$root/tools/bench/run.sh"
. "$bench/compile.sh"

source_dir="$root/examples/learn-$name"
bench_flags=''
default=16
case $name in
    fold) kinds=1; default=40 ;;
    hidden-fold) kinds=2 ;;
    tree-outputs) kinds='3 4 5' ;;
    length-tree) kinds=6; bench_flags='--all-inputs' ;;
    sequence-tree) kinds=7; bench_flags='--all-inputs' ;;
    stream-tree) kinds=8; bench_flags='--all-inputs' ;;
    stop-tree) kinds=9; bench_flags='--all-inputs' ;;
    predicate-tree) kinds=10; bench_flags='--all-success --stop-predicate' ;;
    function-tree) kinds=11; bench_flags='--all-inputs --failures' ;;
    generalize-tree) kinds=12; bench_flags='--all-inputs --isolate-fold' ;;
    stream-count) kinds=13 ;;
    *) exit 2 ;;
esac
bench_init "$default" "$@"
[ $((all_inputs + failures + isolate_fold)) -le 1 ] || bench_bad_option
bench_build "$bench/src"
"$clock" order "$trials" > "$tmp/order"
jq -r 'join(",")' "$tmp/order" > "$tmp/sides"
order=$(jq -r 'join("")' "$tmp/order")
mkdir "$tmp/source"
cp -R "$source_dir/src" "$source_dir/Kamotsu.toml" "$tmp/source/"
if [ "$stop_predicate" = 1 ]; then
    jq -Rrs -f "$bench/supplied.jq" "$source_dir/src/tree.mkt" > "$tmp/source/src/tree.mkt"
fi

# For the isolated comparison preserve the fitted decoder and reservation
# schedule on both sides. Use a fresh proof and a second native test.
isolate() {
    mkdir "$tmp/traversals"
    cp -R "$package/src" "$package/Kamotsu.toml" "$tmp/traversals/"
    jq -Rrs -f "$bench/traversals.jq" "$package/src/tree.mkt" > "$tmp/traversals/src/tree.mkt"
    package=$tmp/compared
    start=$("$clock")
    "$kamotsu" --package "$tmp/traversals" learn --compare --item tree::labels --as tree::both \
        --prove-equivalent "$source_dir/domain.json" --out "$package"
    duration=$(($("$clock") - start))
    jq -cS . "$package/learn.json" > "$tmp/comparison.json"
    "$driver" "$kind" 3 0 "$tmp/comparison.json"
    bench_replay "$package"
    "$kamotsu" --package "$package" test --native
    jq --argjson elapsed "$duration" --argjson replay "$replay" \
       '{comparison:.,compare_command_ns:$elapsed,comparison_replay_ns:$replay,
         reference:"full fold with fitted decoder"}' "$package/learn.json" > "$tmp/extra"
}

run_tree() {
    item=labels target=both inputs=$source_dir/inputs.json
    mode=0 replay=0
    set --
    case $kind in
        1|2)
            item=score target=preview inputs=$source_dir/trees.json
            if [ "$kind" = 2 ]; then set -- --hidden-width auto; fi ;;
        3|4|5)
            inputs=$root/examples/learn-hidden-fold/trees.json
            case $kind in 3) item=totals target=root ;; 4) item=scores target=each ;; esac
            set -- --hidden-width auto ;;
        *)
            width=2
            case $kind in
                6) length=learned ;;
                13) length=sequence width=1 item=exact target=preview ;;
                *) length=$(printf '%s' "$name" | sed 's/-tree$//') ;;
            esac
            domain=$source_dir/domain.json scope=$source_dir/domain.json
            if [ "$all_inputs" = 1 ]; then scope=all mode=1; fi
            if [ "$all_success" = 1 ]; then scope=all-success mode=1; fi
            if [ "$failures" = 1 ]; then domain=$source_dir/failures.json scope=$source_dir/failures.json mode=2; fi
            set -- --hidden-width "$width" --output-length "$length" --prove-equivalent "$scope"
            if [ "$stop_predicate" = 1 ]; then set -- "$@" --stop-predicate tree::finished; fi ;;
    esac
    package=$tmp/$target
    bench_learn "$tmp/source" "$package" "tree::$item" "tree::$target" \
        --architecture fold --inputs "$inputs" --max-error 0 --selection native "$@"
    fit=$package/learn.json
    bench_selection "$fit" "tree::$item" fold 0 > /dev/null
    if [ "$kind" = 2 ]; then
        jq -e '.model.trials as $all | [.attempts[] | select(.accepted) | .ranks[0] as $rank |
            $all[] | select(.rank == $rank) | .hidden_width] | unique == [2,3,4]' "$fit" >/dev/null
    fi
    if [ "$failures" = 1 ]; then
        jq -e 'all(.attempts[] | select(.accepted); .optimization == null)' "$fit" >/dev/null
    fi
    jq -cS . "$fit" > "$tmp/checked.json"
    "$driver" "$kind" "$mode" "$stop_predicate" "$tmp/checked.json" > "$tmp/fixtures"
    if [ "$kind" -ge 6 ]; then bench_replay "$package"; fi
    "$kamotsu" --package "$package" test --native
    jq --argjson elapsed "$learned" --argjson replay "$replay" --arg target "$target" \
       '{fit:.,target:$target,learn_command_ns:$elapsed} +
        if $replay > 0 then {equivalence_replay_ns:$replay} else {} end' "$fit" >> "$tmp/fits"
    if [ "$kind" -ge 7 ] && [ "$kind" -le 12 ]; then
        jq --argjson kind "$kind" --argjson supplied "$stop_predicate" \
           --slurpfile fit "$fit" --slurpfile training "$inputs" -f "$bench/domain.jq" "$domain" > "$tmp/coverage"
    fi
    if [ "$isolate_fold" = 1 ]; then isolate; fi
    compile_tree
    "$tmp/tree" "$order" < "$tmp/fixtures" > "$tmp/raw"
    [ -s "$tmp/raw" ] || exit 1
    while IFS= read -r batch; do
        printf '%s\n' "$batch" > "$tmp/batch"
        jq -r '.raw | join(",")' "$tmp/batch" > "$tmp/pairs"
        "$clock" summary "$(jq '.items' "$tmp/batch")" "@$tmp/sides" "@$tmp/pairs" > "$tmp/stats"
        jq -c --argjson kind "$kind" --arg target "$target" --slurpfile stats "$tmp/stats" \
            -f "$bench/workload.jq" "$tmp/batch" > "$tmp/row"
        jq -r 'def rounded: . * 1000 | round / 1000;
           "\(.name)  \(.exact_ns_per_item|rounded) -> \(.learned_ns_per_item|rounded) ns/item"
           + "  \(.median_paired_speedup|rounded)x  \(.learned_wins)/\(.first_side|length) wins"' "$tmp/row"
        cat "$tmp/row" >> "$tmp/workloads"
    done < "$tmp/raw"
}

echo '{}' > "$tmp/extra"
echo '{}' > "$tmp/coverage"
for kind in $kinds; do run_tree; done
jq -n --arg host "$(uname -srm)" --arg compiler "$(clang --version | head -1)" \
    --argjson kind "$kind" --slurpfile fits "$tmp/fits" --slurpfile workloads "$tmp/workloads" \
    --slurpfile extra "$tmp/extra" --slurpfile coverage "$tmp/coverage" \
    -f "$bench/report.jq" > "$tmp/report"
if [ -n "$report" ]; then cp "$tmp/report" "$report"; fi
