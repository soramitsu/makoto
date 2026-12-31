#!/bin/sh
# check.sh MAKOTOC LEARN_REPLAY
# Compile the original success and failure cases together so every check
# sees one admitted program. The domain oracle below uses no fitted models.
set -eu
test "$#" = 2 || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
front=$1
replay=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-equivalence.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
core=$tmp/program.json
"$front" emit-core --std "$tmp/std" "$here" > "$core"

refuse() {
    rc=0
    "$replay" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/out" ] || ! grep -Fq 'learn-replay: finite comparison refused' "$tmp/err"; then
        echo "unexpected comparison result ($rc) for $*" >&2
        cat "$tmp/err" >&2
        exit 1
    fi
}
counterexample() {
    refuse "$core" "main::$1" "main::$2" "$tmp/$3"
    shift 3
    for message do
        if ! grep -Fq -- "$message" "$tmp/err"; then
            echo "missing diagnostic $message" >&2
            cat "$tmp/err" >&2
            exit 1
        fi
    done
}
cases() {
    "$replay" --cases "$core" "main::$1" "$tmp/$2" > "$tmp/$2.cases"
}
compare() {
    "$replay" "$core" "main::$1" "main::$2" "$tmp/$3" > "$tmp/report"
    jq -e --slurpfile domain "$tmp/$3" '.status == "proved" and .domain == $domain[0]' "$tmp/report" >/dev/null
}

# Pass duplicate keys as original bytes, before any JSON normalization.
while read -r item json; do
    printf '%s\n' "$json" > "$tmp/bad"
    refuse --cases "$core" "main::$item" "$tmp/bad"
done <<'BAD'
tree {"kind":"tree","max_nodes":1,"max_nodes":2,"values":[1]}
tree {"kind":"tree","kind":"graph","max_nodes":1,"values":[1]}
tree {"kind":"tree","max_nodes":1,"max_edges":1,"values":[1]}
graph {"kind":"graph","max_nodes":1,"values":[1]}
graph {"kind":"graph","max_nodes":1,"max_edges":17,"values":[1]}
graph {"kind":"graph","max_nodes":1,"max_edges":0,"values":[256]}
tree {"kind":"tree","max_nodes":0,"values":[1]}
tree {"kind":"tree","max_nodes":1,"values":[]}
tree {"kind":"tree","max_nodes":1,"values":[0,0]}
tree {"kind":"tree","max_nodes":3,"values":[0],"allocation":"sometimes"}
BAD

printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":2,"values":[1,2]}' > "$tmp/roundtrip"
compare graph graph_preview roundtrip
printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":2,"values":[0,1]}' > "$tmp/graph"
cases graph graph
refuse --cases "$core" main::graph "$tmp/graph" "$tmp/report"
# Two labels on a singleton give 2*(1+2+4) cases. For two vertices
# the four labelings give 4*(1+8+64), including parallel self-loops.
jq -e 'length == 306 and (unique|length) == 306 and
    any(.[]; . == {nodes:[[1],[0]],edges:[[0,0],[0,0]],edge_features:[[1],[0]]})' \
    "$tmp/graph.cases" >/dev/null
compare graph graph_preview graph
jq -e '.inputs == 306 and .output_rows == 300 and .coordinates == 600 and
    .teacher_digest != .candidate_digest' "$tmp/report" >/dev/null
"$replay" "$core" main::graph main::graph_preview "$tmp/graph" "$tmp/report" > "$tmp/out"
test ! -s "$tmp/out"

printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":0,"values":[4,7]}' > "$tmp/features"
cases features features
jq -e 'length == 20 and (unique|length) == 20 and
    any(.[]; . == {nodes:[[4,7],[7,4]],edges:[]})' "$tmp/features.cases" >/dev/null
compare features features_preview features
jq -e '.inputs == 20 and .coordinates == 0' "$tmp/report" >/dev/null

printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":2,"values":[9]}' > "$tmp/nine"
for candidate in graph_short graph_skips_nine; do
    counterexample graph "$candidate" nine counterexample 'teacher returned 1 rows' edge_features
done
printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":2,"values":[0]}' > "$tmp/zero"
compare graph graph_zero zero
printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":2,"values":[0,9]}' > "$tmp/change"
counterexample graph graph_zero change counterexample 'row 0' '[9]'

# Two integer choices and a Boolean give four labels per node. The
# numbers of ordered binary shapes of sizes one through three are 1,2,5.
printf '%s\n' '{"kind":"tree","max_nodes":3,"values":[0,1]}' > "$tmp/tree"
cases tree tree
jq -e 'length == 356 and (unique|length) == 356 and
    any(.[]; . == {x:1,left:null,flag:true,right:null})' "$tmp/tree.cases" >/dev/null
compare tree tree_preview tree
jq -e '.inputs == 356' "$tmp/report" >/dev/null
printf '%s\n' '{"kind":"tree","max_nodes":3,"values":[-1]}' > "$tmp/negative"
counterexample tree tree_preview negative 'allocation failed' true -1
printf '%s\n' '{"kind":"tree","max_nodes":3,"values":[128]}' > "$tmp/unsigned"
refuse "$core" main::tree main::tree_preview "$tmp/unsigned"
printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":2,"values":[1]}' > "$tmp/one"
refuse "$core" main::tree main::tree_preview "$tmp/one"
printf '%s\n' '{"kind":"tree","max_nodes":3,"values":[1]}' > "$tmp/unary"
compare chain chain_preview unary
jq -e '.inputs == 14' "$tmp/report" >/dev/null
counterexample contract contract_bad unary checks

for shape in links wide; do
    cases "$shape" unary
    jq -e --arg shape "$shape" '
        (if $shape == "links" then {} else
            reduce range(17) as $i ({}; .["f"+($i|tostring)] = 1) end) as $p |
        ($p + {next:null}) as $one | ($p + {next:$one}) as $two |
        . == [$one, $two, $p + {next:$two}]' "$tmp/unary.cases" >/dev/null
    compare "$shape" "${shape}_preview" unary
    jq -e '.inputs == 3 and .output_rows == 0 and .coordinates == 0' "$tmp/report" >/dev/null
done

printf '%s\n' '{"kind":"graph","max_nodes":16,"max_edges":16,"values":[0,1,2,3,4,5,6]}' > "$tmp/large"
counterexample graph graph_preview large 65536
jq -nc '{kind:"tree",max_nodes:16,values:[range(100)]}' > "$tmp/large"
counterexample tree tree_preview large 65536

for kind in graph tree; do
    name=main::${kind}_steps
    refuse --cases "$core" "$name" "$tmp/$kind"
    for steps in null '[]' '[-1]' '[1,1]' '[0.5]'; do
        jq -c --argjson steps "$steps" '.steps = $steps' "$tmp/$kind" > "$tmp/bad"
        refuse --cases "$core" "$name" "$tmp/bad"
    done
    # Preserve the full unsigned word as decimal text before passing to jq.
    sed 's/}$/,"steps":[0,257,18446744073709551615]}/' "$tmp/$kind" > "$tmp/horizon"
    refuse --cases "$core" "main::$kind" "$tmp/horizon"
    cases "${kind}_steps" horizon
    sed -E 's/("steps":[[:space:]]*)([0-9]+)/\1"\2"/g' "$tmp/horizon.cases" > "$tmp/exact"
    jq -e --arg kind "$kind" --slurpfile plain "$tmp/$kind.cases" '
        . as $cases | $plain[0] as $base | ["0","257","18446744073709551615"] as $steps |
        length == 3*($base|length) and (unique|length) == length and
        all(range(length); . as $i | $cases[$i] |
            .steps == $steps[$i%3] and
            (if $kind == "tree" then .tree else del(.steps) end) == $base[($i / 3 | floor)])' \
        "$tmp/exact" >/dev/null
    "$replay" "$core" "$name" "main::${kind}_preview_steps" "$tmp/horizon" > "$tmp/report"
    jq -e --slurpfile inputs "$tmp/exact" '.inputs == ($inputs[0]|length)' "$tmp/report" >/dev/null
    if [ "$kind" = tree ]; then
        counterexample tree_steps tree_wrong_step horizon 'allocation failed' '"steps":257' '"tree":'
    fi
    jq -c '.steps = [range(256)]' "$tmp/$kind" > "$tmp/large"
    refuse --cases "$core" "$name" "$tmp/large"
done

# For empty edge lists, only the preview makes a reservation.
jq -c '.allocation = "all"' "$tmp/graph" > "$tmp/all"
compare graph graph_preview all
jq -e '.inputs == 306 and .paths == 612 and .output_rows == 300 and .max_queries == 1' \
    "$tmp/report" >/dev/null
printf '%s\n' '{"kind":"tree","max_nodes":3,"values":[0],"allocation":"all"}' > "$tmp/fail"
counterexample tree tree_reserve fail 'failures [0]' 'only candidate returned AllocError'
echo 'Checked all nine equivalence cases, including 306 graphs, 356 trees and 612 allocation paths.'
