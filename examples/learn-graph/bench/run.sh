#!/bin/sh
# Launch a fitted graph library with the shared Makoto workload and its
# original ABI bridge. All files produced by the compiler live under tmp.
set -eu
here=$1
shift
root=$(CDPATH='' cd -- "$here/../.." && pwd -P)
. "$root/tools/bench/run.sh"
suite=$root/examples/learn-graph/bench
family=${here##*/}
if [ "$family" = learn-length-graph ]; then bench_flags=--all-inputs; fi
bench_init 16 "$@"
bench_build "$suite/src"
"$clock" order "$trials" > "$tmp/sides.json"
jq -r 'join(",")' "$tmp/sides.json" > "$tmp/sides"
sides=$(tr -d ',\n' < "$tmp/sides")
host=$(uname -srm)
compiler=$(clang --version | head -n 1)

# The simple score examples export their ABI. Array and vector results
# use the exact function and record IDs in the regenerated Core.
compile_pair() {
    case "$mode" in
        p|d|f|r|s|h)
            "$makotoc" emit-c --release --library "$out" > "$tmp/unit.c"
            case $mode in
                p|d) bridge=$root/examples/learn-graph/bench.c; set -- -DSCALAR ;;
                *) bridge=$root/examples/learn-features/bench.c; set -- ;;
            esac
            symbol=makoto_${#module}${module}_${#module}${module}
            set -- "$@" "-DBENCH_REFERENCE=${symbol}_signal" "-DBENCH_PREVIEW=${symbol}_preview"
            ;;
        *)
            "$makotoc" emit-core "$out" > "$tmp/core"
            fn_id() {
                jq -er --arg name "$1" '.fns|to_entries|
                    map(select(.value.name=={module:"flow",name:$name}))|
                    if length == 1 then .[0].key else error("expected a unique function") end' "$tmp/core"
            }
            teacher=$(fn_id "$item")
            preview=$(fn_id "$target")
            set -- "-DTEACHER=mk_fn$teacher" "-DPREVIEW=mk_fn$preview"
            case "$mode" in
                t|a|i)
                    record=$(jq -er '[.types|to_entries[]|select(.value.Struct.name=={module:"flow",name:"Totals"})|.key]|
                        if length == 1 then .[0] else error("missing Totals") end' "$tmp/core")
                    set -- "$@" "-DTOTALS=mk_s$record"
                    case $mode in
                        t) set -- "$@" -DROOT ;;
                        a) set -- "$@" -DALL_NODES ;;
                        i) set -- "$@" -DSINGLE ;;
                    esac ;;
                v) set -- "$@" -DVARIABLE -DTWO_CHANNELS ;;
                w) set -- "$@" -DVARIABLE ;;
                l)
                    jq -e --argjson t "$teacher" --argjson p "$preview" \
                        '[.fns[$t].ret,.fns[$p].ret]|all(.=={"Vec":{"Int":"U8"}})' "$tmp/core" >/dev/null
                    set -- "$@" -DFILTER ;;
            esac
            "$makotoc" emit-c --release "$out" > "$tmp/unit.c"
            bridge=$here/bench.c
            ;;
    esac
    printf '\n' >> "$tmp/unit.c"
    cat "$bridge" "$suite/timer.c" >> "$tmp/unit.c"
    clang -std=c11 -O3 -fPIC -D_POSIX_C_SOURCE=200809L -D_DARWIN_C_SOURCE -Dmain=mk_package_entry \
        "$@" "$tmp/unit.c" -o "$tmp/paired"
}

# Validate the selection independently before invoking either fitted function.
fit() {
    out=$tmp/$mode
    bench_learn "$here" "$out" "$module::$item" "$module::$target" \
        --selection native --architecture gnn --max-error 0 "$@"
    fit_file=$out/learn.json
    bench_selection "$fit_file" "$module::$item" gnn 0 > "$tmp/variants"
}

reject() {
    status=0
    "$kamotsu" --package "$here" learn --item "$module::signal" --as "$module::preview" \
        --architecture gnn --inputs "$here/graphs.json" --selection native --max-error 0 \
        "$@" --out "$tmp/rejected" > "$tmp/attempt" 2>&1 || status=$?
    if [ "$status" != 1 ] || [ -e "$tmp/rejected" ] || ! grep -q K0603 "$tmp/attempt"; then
        cat "$tmp/attempt" >&2
        echo 'expected rejection of the smaller model' >&2
        exit 1
    fi
}

native_examples() {
    "$kamotsu" --message-format json --package "$out" test --native > "$tmp/examples"
    jq -se --argjson examples "$1" --argjson matches "$2" '
        [.[]|select(.kind=="example")] as $cases |
        [$cases[]|select(.mode=="native" and .passed and (.skipped|not))|.name]|unique as $native |
        ($native|length)==$examples and
        ([$cases[]|select(.stated_outcome_matches)|.name|select(. as $n|$native|index($n))]|unique|length)==$matches
    ' "$tmp/examples" >/dev/null
}

measure() {
    compile_pair
    checks=0
    if [ "$mode" != s ]; then
        "$driver" "$mode" - > "$tmp/batch"
        checks=$("$tmp/paired" < "$tmp/batch")
    fi
    : > "$tmp/workloads"
    index=0
    while [ "$index" -lt "$1" ]; do
        "$driver" "$mode" "$index" > "$tmp/batch"
        "$tmp/paired" "$sides" "$tmp/durations" < "$tmp/batch" > "$tmp/meta"
        paste -sd, "$tmp/durations" > "$tmp/pairs"
        items=$(jq -er .items "$tmp/meta")
        "$clock" summary "$items" "@$tmp/sides" "@$tmp/pairs" > "$tmp/summary"
        jq -cs 'add' "$tmp/meta" "$tmp/summary" >> "$tmp/workloads"
        index=$((index + 1))
    done
    jq -r 'def rounded($n): (. * $n | round) / $n;
        "\(.name)   \(.exact_ns_per_item | rounded(1000)) → \(.learned_ns_per_item | rounded(1000)) ns/item   \(.median_paired_speedup | rounded(100))×   \(.learned_wins)/\(.first_side|length) wins"' \
        "$tmp/workloads"
    jq -n --arg host "$host" --argjson learned "$learned" --argjson checks "$checks" \
        --slurpfile fit "$fit_file" --slurpfile workloads "$tmp/workloads" --slurpfile variants "$tmp/variants" \
        '{host:$host,learn_command_ns:$learned,fit:$fit[0],fallback_checks:$checks,
          workloads:$workloads,optimization_comparison:$variants[0]}' > "$tmp/$mode.json"
}

item=signal
target=preview
case $family in
    learn-graph)
        mode=p module=paths
        reject --hops 1
        fit --inputs "$here/graphs.json" --hops 2
        jq -e '.model.hops==2 and .validation.exact==25' "$fit_file" >/dev/null
        "$kamotsu" --package "$out" test --native
        measure 7
        bench_learn "$here" "$tmp/auto" paths::signal paths::preview --inputs "$here/graphs.json" \
            --architecture auto --max-error 28 --hops 2 --selection native
        bench_selection "$tmp/auto/learn.json" paths::signal auto 28 >/dev/null
        jq -e '.model.trials as $trials |
            [.attempts[]|select(.accepted)|.ranks[0] as $rank|$trials[]|select(.rank==$rank)] |
            any(.family=="gnn" and .score.max_error==0) and any(.family!="gnn" and .score.max_error==28)' \
            "$tmp/auto/learn.json" >/dev/null
        jq --slurpfile comparison "$tmp/auto/learn.json" \
            'del(.fallback_checks)+{architecture_comparison:$comparison[0]}' "$tmp/p.json" > "$tmp/result" ;;
    learn-features|learn-deep-features)
        if [ "$family" = learn-features ]; then mode=f module=features hops=2 count=32
        else mode=r module=relays hops=8 count=48; fi
        reject --hops "$((hops - 1))"
        fit --inputs "$here/graphs.json" --hops "$hops"
        jq -e --argjson hops "$hops" --argjson count "$count" '
            .model.hops==$hops and .model.node_weights==[1,2] and .model.edge_weights==[2,-1]
            and .validation.exact==$count' "$fit_file" >/dev/null
        if [ "$mode" = f ]; then
            native_examples 8 6
            measure 8
            "$driver" s + > "$tmp/small.json"
            mode=s
            fit --inputs "$tmp/small.json" --hops 2
            measure 1
            jq --slurpfile small "$tmp/s.json" '
                .small_graph_profile=($small[0]|.workload=.workloads[0]|del(.host,.workloads,.fallback_checks))' \
                "$tmp/f.json" > "$tmp/result"
        else
            native_examples 7 5
            measure 5
            jq 'del(.optimization_comparison)' "$tmp/r.json" > "$tmp/result"
        fi ;;
    learn-deep-graph)
        mode=d module=walks
        reject --hops 7
        for width in 1 2; do
            fit --inputs "$here/graphs.json" --hops 8 --hidden-width "$width"
            jq -e --argjson width "$width" '
                .model.hops==8 and .validation.exact==24 and
                ($width==1 or (.model.readout.weights==[1,1] and all(.model.layers[]; .own[1][0]==1)))' \
                "$fit_file" >/dev/null
            native_examples 7 5
            measure 5
            jq 'del(.fallback_checks,.optimization_comparison)' "$tmp/d.json" > "$tmp/width$width"
            mv "$out" "$tmp/fitted$width"
        done
        jq --slurpfile wide "$tmp/width2" '.two_channels=$wide[0]' "$tmp/width1" > "$tmp/result" ;;
    learn-hidden)
        mode=h module=balance
        reject --hops 2 --hidden-width 1
        fit --inputs "$here/graphs.json" --hops 2 --hidden-width auto
        jq -e '.validation.exact==48 and .model.hops==2 and .model.readout.weights[:2]==[1,-1]
            and .proof.assumptions==0' "$fit_file" >/dev/null
        jq -e '.model.trials as $trials |
            reduce (.attempts[]|select(.accepted)) as $a ({};
              ($trials[]|select(.rank==$a.ranks[0])|.hidden_width|tostring) as $w |
              .[$w][$a.optimization // "standard"]=$a.native.candidate_ns) |
            select(keys==["2","3","4"] and all(.[]; keys==["small-graph-gather","standard"]))' \
            "$fit_file" > "$tmp/timings"
        native_examples 7 5
        measure 7
        jq --slurpfile costs "$tmp/timings" 'del(.optimization_comparison)+{candidate_ns_by_width:$costs[0]}' \
            "$tmp/h.json" > "$tmp/result" ;;
    learn-outputs|learn-variable-graph)
        module=flow
        if [ "$family" = learn-outputs ]; then modes='t a i'; else modes='v w'; fi
        for mode in $modes; do
            case $mode in
                t) item=at target=preview width=2 count=8
                    set -- --inputs "$root/examples/learn-hidden/graphs.json" ;;
                a|v) item=nodes target=all width=2 count=6
                    set -- --inputs "$root/examples/learn-outputs/nodes.json" ;;
                i|w) item=incoming target=amounts width=1 count=6
                    set -- --samples 32 ;;
            esac
            fit --hops "$width" "$@"
            jq -e --argjson width "$width" --arg target "$target" --arg family "$family" '
                .model.output_channels==$width and
                .model.output_scope==(if $target=="preview" then "root" else "nodes" end) and
                .validation.exact_coordinates==.validation.coordinates and .proof.assumptions==0 and
                (if $family=="learn-outputs" then ([.attempts[]|select(.accepted)]|length)==2
                 else .model.variable_length and .model.node_capacity==null and .validation.exact==.validation.inputs end)
            ' "$fit_file" >/dev/null
            "$kamotsu" --package "$out" test --native
            if [ "$family" = learn-variable-graph ]; then count=10; fi
            measure "$count"
            jq -c --arg key "$target" '.+{key:$key}' "$tmp/$mode.json" >> "$tmp/results"
        done
        jq -s '{host:.[0].host,fits:map(.fit),workloads:[.[].workloads[]],
            fallback_checks:(map({key:.key,value:.fallback_checks})|from_entries),
            learn_command_ns:(map({key:.key,value:.learn_command_ns})|from_entries)}' "$tmp/results" > "$tmp/result" ;;
    learn-length-graph)
        mode=l module=flow item=incoming target=amounts
        scope=$here/domain.json
        if [ "$all_inputs" = 1 ]; then scope=all; fi
        fit --hops 1 --hidden-width 1 --inputs "$here/inputs.json" --output-length learned --prove-equivalent "$scope"
        jq -e --argjson all "$all_inputs" --slurpfile domain "$here/domain.json" '
            .model.output_length=="learned" and .model.output_channels==1 and
            .model.emission=={feature:0,threshold:5,below:0,above:1} and
            .validation.exact==16 and .validation.exact_coordinates==32 and .validation.exact_lengths==16 and
            .proof.assumptions==0 and (.equivalence|.status=="proved" and
            (if $all==1 then .domain=="all" and .method=="core-identity-v1" and
                .teacher_digest==.candidate_digest and .canonical_bytes>0
             else .method=="exhaustive-interpreter-v1" and .inputs==728 and .output_rows==1044 and
                .coordinates==1044 and .domain==$domain[0] end))
        ' "$fit_file" >/dev/null
        bench_replay "$out"
        "$kamotsu" --package "$out" test --native
        measure 9
        jq --arg compiler "$compiler" --argjson replay "$replay" 'del(.optimization_comparison)+
            {compiler:$compiler,flags:["-std=c11","-O3","-fPIC"],equivalence_replay_ns:$replay}' \
            "$tmp/l.json" > "$tmp/result" ;;
esac
if [ -n "$report" ]; then cat "$tmp/result" > "$report"; fi
