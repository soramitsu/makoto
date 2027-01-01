# `plan` and `why` on packages that are read in place.
. "$tests/lib.sh"
profile=makoto-linear/3
diamond . -
file leaf/Kotowari.toml '[specification]
positive_examples = 3'
cd app
run plan
json plan
run plan --release
json plan --release
run plan --release --locked
run plan --release --native-proofs
run plan --release --lean-proofs
json plan --release --lean-proofs
KAMOTSU_JOBS=many KAMOTSU_WITNESS_CACHE_BYTES=12 KAMOTSU_EVIDENCE_CACHE=$work/cache json plan
KAMOTSU_EVIDENCE_CACHE='' XDG_CACHE_HOME=$work/cache run plan
run why leaf
json why leaf
run why leaf --all-paths
json why --all-paths leaf
run why app
json why app
run why absent
json why absent
cd ../leaf
run plan
json plan
json plan --release
run --package ../left why leaf
tree ..
note 'A long list of paths, and more of them than 64 bits can count'
cd ..
mkdir many
for name in a b c d e; do package "many/$name" $name $name leaf=../../leaf; done
package many/app app - leaf=../../leaf e=../e a=../a c=../c d=../d b=../b
json --package many/app why leaf
json --package many/app why leaf --all-paths
run --package many/app why leaf
layers() { # COUNT
    below='leaf=../../leaf'
    i=$1
    while [ "$i" -gt 0 ]; do
        i=$((i-1))
        # shellcheck disable=SC2086
        package "layers/a$i" "a$i" "a$i" $below
        # shellcheck disable=SC2086
        package "layers/b$i" "b$i" "b$i" $below
        below="a$i=../a$i b$i=../b$i"
    done
    # shellcheck disable=SC2086
    package layers/app app - $below
}
layers 8
json --package layers/app why leaf --all-paths
run --package layers/app why leaf
layers 64
json --package layers/app why leaf
note 'Names that are no file, and eight writers of one record'
file record original
for path in record/ record/. missing/; do run --package app plan --emit "$path" --for check; done
show record
for number in 1 2 3 4 5 6 7 8; do
    "$tool" --package app plan --emit same.json --for check > "$log/writer.$number" 2>&1 &
done
wait
show same.json
note "$(echo *)"
