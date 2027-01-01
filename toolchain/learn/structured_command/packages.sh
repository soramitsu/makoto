#!/bin/sh
# Write the packages of the recorded cases.
#   packages.sh NEW_DIRECTORY
# They are copies of the examples. Some of them have other sources from
# `cases`, more fields or more inputs.
set -eu
[ "$#" -eq 1 ] || { echo "usage: packages.sh NEW_DIRECTORY" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
cases=$root/toolchain/learn/structured_command/cases
mkdir "$1"
cd "$1"
copy() {
    mkdir "$2"
    cp "$root/examples/$1/Kamotsu.toml" "$2/"
    for file in "$root/examples/$1"/*.json; do
        [ ! -f "$file" ] || cp "$file" "$2/"
    done
    cp -R "$root/examples/$1/src" "$2/"
}
copy learn learn
for name in custom-stop features fold function-graph graph hidden hidden-fold length-graph length-tree outputs predicate-tree recursive relay \
    sequence-tree shapes stop-graph stream-count stream-graph stream-tree tree tree-outputs variable-graph; do copy "learn-$name" "$name"; done

# Inputs that a directory shares with another one, and refused inputs.
cp hidden/graphs.json outputs/graphs.json
cp hidden-fold/trees.json tree-outputs/trees.json
cp outputs/nodes.json variable-graph/nodes.json
two() { printf '[%s,%s]' "$2" "$3" > "$1"; }
row='{"nodes":[1],"edges":[],"root":0}'
two outputs/bad0.json "$row" "$row"
row=$(awk 'BEGIN { printf "{\"nodes\":[0"; for (i = 1; i < 65; i++) printf ",0"; printf "],\"edges\":[]}" }')
two outputs/bad1.json "$row" "$row"
row='{"nodes":[4],"edges":[[0,1]]}'
two outputs/bad2.json "$row" "$row"
row='{"nodes":[1],"edges":[],"steps":1}'
two stream-graph/bad0.json '{"nodes":[1],"edges":[]}' "$row"
i=1
for steps in -1 1.5 '"3"' '{}'; do
    two "stream-graph/bad$i.json" "{\"nodes\":[1],\"edges\":[],\"steps\":$steps}" "$row"
    i=$((i+1))
done
row='{"nodes":[[7,3]],"edges":[[0,0]],"edge_features":[[1,2]],"root":0}'
two features/bad0.json "$row" '{"nodes":[[7]],"edges":[[0,0]],"edge_features":[[1,2]],"root":0}'
two features/bad1.json "$row" '{"nodes":[[7,3]],"edges":[[0,1]],"edge_features":[[1,2]],"root":0}'
two features/bad2.json "$row" '{"nodes":[[7,3]],"edges":[[0,0]],"edge_features":[],"root":0}'
two features/bad3.json "$row" '{"nodes":[[7,3]],"edges":[[0,0]],"edge_features":[[1,256]],"root":0}'

# A tree with fourteen more fields.
mkdir -p fold-wide/src
cp hidden-fold/Kamotsu.toml fold-wide/
cp hidden-fold/src/*.mkt fold-wide/src/
fields=$(awk 'BEGIN { for (i = 2; i < 16; i++) printf "\"extra%d\":0,", i }')
sed "s/{/{$fields/g" hidden-fold/trees.json > fold-wide/trees.json
awk 'BEGIN { for (i = 2; i < 16; i++) { fields = fields "pub extra" i ": u8,\n    "; values = values "extra" i ":0," } }
    /example score/ { late = 1 }
    !late { sub(/pub left:/,fields "pub left:") }
    late { gsub(/Tree \{/,"Tree { " values) }
    { print }' hidden-fold/src/tree.spec.mkt > fold-wide/src/tree.spec.mkt

# One more tree of depth 18 after the others.
mkdir fold-deep
cp -R fold/Kamotsu.toml fold/src fold-deep/
deep=$(awk 'BEGIN { b = "null"; for (i = 0; i < 18; i++) b = i%2 ? "{\"value\":3,\"left\":null,\"right\":" b "}" : "{\"value\":2,\"left\":" b ",\"right\":null}"; print b }')
tr -d ' \n' < fold/trees.json | sed "s/\\]\$/,$deep]/" | tr -d '\n' > fold-deep/trees.json

# A teacher with too few rows.
mkdir bad-length
cp -R variable-graph/Kamotsu.toml variable-graph/src bad-length/
awk '/pub fn incoming\(/ { found = 1 }
    found && !done && (at = index($0,"{")) { print substr($0,1,at); $0 = "    if x.len() == 1 { return vec_new(); }" substr($0,at+1); done = 1 }
    { print }' variable-graph/src/flow.mkt > bad-length/src/flow.mkt

# Packages with sources of their own.
for name in count-sum count-edges fallible pick drops tree-record; do
    mkdir -p "$name/src"
    cp "$cases/$name"/*.mkt "$name/src/"
done
for name in count-sum count-edges; do
    cp stream-graph/Kamotsu.toml "$name/"
    cp "$cases/$name"/*.json "$name/"
done
cp variable-graph/Kamotsu.toml fallible/
sed 's/modules = \[.*\]/modules = ["values"]/' graph/Kamotsu.toml > pick/Kamotsu.toml
cp shapes/Kamotsu.toml shapes/sequences.json shapes/graphs.json drops/
cp "$cases/drops/inputs.json" drops/
for file in channels.mkt channels.spec.mkt network.mkt network.spec.mkt; do cp "shapes/src/$file" drops/src/; done
cp tree-outputs/Kamotsu.toml tree-outputs/trees.json tree-record/
for file in tree.mkt tree.spec.mkt; do
    awk '/^pub fn totals/ { exit } { print }' "tree-outputs/src/$file" > tree-record/src/head
    cat tree-record/src/head "$cases/tree-record/$file" > "tree-record/src/$file"
    rm tree-record/src/head
done
