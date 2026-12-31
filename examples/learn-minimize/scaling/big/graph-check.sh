#!/bin/sh
# Exercise directed multigraphs through the linked search and v1 reader.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-graph.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
rows=$tmp/graphs
run() {
    "$search" --item network::influence --inputs "$rows" "$@" </dev/null > "$tmp/out"
}
expect() {
    if ! grep -Fq "$1" "$tmp/$2"; then
        echo "Missing $1 in $2" >&2
        head -c 2048 "$tmp/$2" >&2
        exit 1
    fi
}
refuse() {
    code=$1
    shift
    status=0
    "$search" --item network::influence "$@" --save "$tmp/rejected" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$code" ] || [ ! -s "$tmp/error" ] || [ -s "$tmp/out" ] || [ -e "$tmp/rejected" ]; then
        echo "Expected refusal $code without output for $*, got $status" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}

# Two outgoing edges to node 0, a root loop and a non-root loop.
# Root 1 costs 2*3 + 4 outgoing + (8+3+6) incoming. Preserve both
# occurrences of this graph even though their features are equal.
edges='[[1,0],[1,0],[0,1],[1,1],[2,3],[3,1],[2,2],[1,2]]'
multi='{"edges":'"$edges"',"nodes":[8,3,5,6],"root":1}'
incoming='{"edges":[[1,0],[2,0]],"nodes":[10,20,30],"root":0}'
loops='{"edges":[[0,0],[0,0]],"nodes":[4],"root":0}'
single='{"edges":[],"nodes":[7],"root":0}'
printf '[%s,%s,%s,%s,%s]\n' "$multi" "$incoming" "$loops" "$single" "$multi" > "$rows"
run --save "$tmp/whole"
expect '"best":{"input":null,"value":"14","index":3}' out
expect '"evaluations":5,"reused":0,"outside_domain":0,"rechecks":0,"stop":"exhausted"' out
expect '"spans":["3","8","7","4","3","2","24","50"]' out
"$inspect" learn --inspect "$tmp/whole" --json > "$tmp/report"
expect '"item":"network::influence"' report
expect '"input_types":["[u8]","[u32]","[u32]","u32"]' report
expect '"output_type":"u32"' report
expect '"kind":"graph","rows":5' report
expect '"feature_min":[0,0,0,0,0,0,0,0]' report
expect '"features":["node_count","edge_count","root_value","out_degree","in_degree","self_loops","out_sum","in_sum"]' report
# SHA-256 over "makoto.source.v1\0" and the compact sorted-key list.
expect '"digest":"sha256:7c4a1401d7f6011db217e64f12aeeb23ce1b30b762feae36092a30fa83629d52"' report
for pair in 0:27 1:70 2:18 3:14 4:27; do
    expect "{\"index\":${pair%:*},\"value\":\"${pair#*:}\"}" report
done

# Spacing and object key order are immaterial across a 2 + 3 split.
run --probes 2 --save "$tmp/part"
expect '"evaluations":2,"reused":0,"outside_domain":0,"rechecks":0,"stop":"budget"' out
printf '[ {"root":1, "nodes":[8,3,5,6], "edges":%s}, %s, %s, %s, %s ]\n' \
    "$edges" "$incoming" "$loops" "$single" "$multi" > "$rows"
run --probes 3 --resume "$tmp/part" --save "$tmp/part"
expect '"evaluations":3,"reused":2,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
cmp "$tmp/part" "$tmp/whole"
run --resume "$tmp/whole" --at-most 14
expect '"evaluations":0,"reused":5,"outside_domain":0,"rechecks":1,"stop":"target"' out
for edit in 's/"value":"14"/"value":"13"/' 's/"in_sum"/"out_sum"/' \
    's/"index":4/"index":4,"input":["1"]/' 's/"\[u32\]"/"u32"/'; do
    sed "$edit" "$tmp/whole" > "$tmp/edited"
    if cmp -s "$tmp/whole" "$tmp/edited"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse 1 --inputs "$rows" --resume "$tmp/edited" --at-most 14
done
# Swapping two edges or reversing an unrelated edge leaves every
# reduction and cost identical. Both changes invalidate the pool digest.
for edit in 's/\[2,3\],\[3,1\]/[3,1],[2,3]/' 's/\[2,3\]/[3,2]/'; do
    sed "$edit" "$rows" > "$tmp/edited"
    if cmp -s "$rows" "$tmp/edited"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse 1 --inputs "$tmp/edited" --resume "$tmp/whole"
done
printf '[%s,%s,%s,%s,%s]\n' "$incoming" "$multi" "$loops" "$single" "$multi" > "$rows"
refuse 1 --inputs "$rows" --resume "$tmp/whole"
refuse 2
refuse 2 --bounds '[[0,1]]'
refuse 2 --inputs "$rows" --bounds '[]'
refuse 2 --inputs "$rows" --guide network::preview
refuse 2 --inputs "$rows" --at-most 4294967296
printf '[%s,{"nodes":[0],"root":0,"edges":[]}]\n' "$single" > "$rows"
run
expect '"best":{"input":null,"value":"0","index":1}' out
expect '"stop":"type-minimum"' out

# Validate the entire pool before making even one call. Both endpoints
# and the root are local indices. Repeated keys include escaped spellings.
printf '[%s]\n' "$single" > "$rows"
refuse 1 --inputs "$rows"
while IFS= read -r bad; do
    printf '[%s,%s]\n' "$single" "$bad" > "$rows"
    refuse 1 --inputs "$rows" --probes 1
done <<'INVALID'
[]
{"nodes":[1],"edges":[]}
{"nodes":[1],"edges":[],"root":0,"extra":1}
{"nodes":[1],"edges":[],"root":0,"root":0}
{"nodes":[1],"edges":[],"root":0,"\u0072oot":0}
{"nodes":[],"edges":[],"root":0}
{"nodes":1,"edges":[],"root":0}
{"nodes":[1,256],"edges":[],"root":0}
{"nodes":[-1],"edges":[],"root":0}
{"nodes":["1"],"edges":[],"root":0}
{"nodes":[true],"edges":[],"root":0}
{"nodes":[1.0],"edges":[],"root":0}
{"nodes":[1],"edges":[],"root":1}
{"nodes":[1],"edges":[],"root":-1}
{"nodes":[1],"edges":[],"root":"0"}
{"nodes":[1],"edges":[],"root":4294967296}
{"nodes":[1],"edges":{},"root":0}
{"nodes":[1],"edges":[0,0],"root":0}
{"nodes":[1],"edges":[[0]],"root":0}
{"nodes":[1],"edges":[[0,0,0]],"root":0}
{"nodes":[1],"edges":[[1,0]],"root":0}
{"nodes":[1],"edges":[[0,1]],"root":0}
{"nodes":[1],"edges":[[-1,0]],"root":0}
{"nodes":[1],"edges":[[0,"0"]],"root":0}
{"nodes":[1],"edges":[[0,0.0]],"root":0}
INVALID

awk -v g="$single" 'BEGIN { printf "[%s",g; for(i=1;i<4096;i++) printf ",%s",g; print "]" }' > "$rows"
run --probes 1
expect '"value":"14"' out
sed 's/]$/,{"nodes":[7],"edges":[],"root":0}]/' "$rows" > "$tmp/over"
refuse 1 --inputs "$tmp/over" --probes 1

# The largest valid vertex index and the maximum number of self-loops
# give a cost of 2*255 + 4096*(1+255).
awk 'BEGIN {
    printf "{\"nodes\":["
    for(i=0;i<4095;i++) printf "1,"
    printf "255],\"root\":4095,\"edges\":[[4095,4095]"
    for(i=1;i<4096;i++) printf ",[4095,4095]"
    print "]}"
}' > "$tmp/limit"
large=$(cat "$tmp/limit")
printf '[%s,%s]\n' "$large" "$large" > "$rows"
run --probes 1
expect '"value":"1049086"' out
for edit in 's/"nodes":\[/"nodes":[1,/' 's/"edges":\[/"edges":[[0,0],/'; do
    sed "$edit" "$tmp/limit" > "$tmp/edited"
    printf '[%s,%s]\n' "$single" "$(cat "$tmp/edited")" > "$rows"
    refuse 1 --inputs "$rows" --probes 1
done

# 63*4096 + 2048 vertices and two endpoints for each of 1024 edges.
# Reaching 262144 values is valid. One extra singleton exceeds the cap.
awk 'BEGIN {
    print "["
    for(i=0;i<64;i++) {
        if(i) print ","
        printf "{\"nodes\":[1"
        n=(i==63 ? 2048 : 4096)
        for(j=1;j<n;j++) printf ",1"
        printf "],\"root\":0,\"edges\":["
        if(i==63) {
            printf "[1,1]"
            for(j=1;j<1024;j++) printf ",[1,1]"
        }
        print "]}"
    }
    print "]"
}' > "$rows"
run --probes 1
expect '"value":"2"' out
sed '$s/^]/,{"nodes":[1],"root":0,"edges":[]}]/' "$rows" > "$tmp/over"
refuse 1 --inputs "$tmp/over" --probes 1
echo 'Directed graph reductions, ordered inputs, resume, limits and refusal checks passed.'
