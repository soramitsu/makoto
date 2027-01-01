#!/bin/sh
# Model one witness and two Core versions without running archive code.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/adaptive_release
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"

refuse() {
    if "$bin" "$@" >reply 2>why || [ -s reply ]; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    grep -Fq 'invalid adaptive release inputs' why
}
hash() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
id() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | hash; }

name=niue_fee_reconciliation
release=package/target/release
mkdir -p "$release/$name.evidence" package/src
printf '{"fns":[]}' >"$release/$name"
artifact=sha256:$(id artifact "$release/$name")
core=sha256:$(id core "$release/$name")
test "$("$bin" core "$artifact" "$release/$name")" = "$core"
refuse core "$core" "$release/$name"
printf 'witness' >witness
key=$(id evidence witness)
cp witness "$release/$name.evidence/$key"
printf 'lock' >package/Kamotsu.lock
printf 'source' >kernel.c
printf '[' >files
printf '{' >sources
comma=''
for role in manifest module proof spec; do
    case $role in
        manifest) path=Kamotsu.toml ;;
        module) path=src/reconciliation.mkt ;;
        *) path=src/reconciliation.$role.mkt ;;
    esac
    printf '%s' "$role" >"package/$path"
    printf '%s{"digest":"sha256:%s","path":"%s","role":"%s"}' \
        "$comma" "$(id source "package/$path")" "$path" "$role" >>files
    printf '%s"%s":"%s"' "$comma" "$path" "$(hash <"package/$path")" >>sources
    comma=,
done
printf ']' >>files
printf '}' >>sources
cat >"$release/$name.ofuda" <<EOF
{"artifact":{"name":"$name","size":10,"digest":"$artifact"},"core":"$core",
 "assumptions":[],"intrinsics":[],"partial":[],"codegen":{"evidence_kind":"model"},
 "sources":{"files":$(cat files),"tree":"sha256:$(id source-tree files)"},
 "summary":{"open":0,"assumed":0,"proved":1,"total":1},
 "obligations":[{"id":"row","class":"assert","goal":"original","status":"proved","axioms":[],"evidence":"sha256:$key"}]}
EOF
write_pins() {
    cat >pins <<EOF
{"ofuda":"$(id ofuda "$release/$name.ofuda")","total":1,"lock":"$(hash <package/Kamotsu.lock)",
 "c_sha256":"$(hash <kernel.c)","sources":$(cat sources)}
EOF
}
write_pins
cp -R package locked
"$bin" release . pins >observed
grep -Fq '"obligations":1' observed
grep -Fq "$artifact" observed
printf 'changed' >>locked/Kamotsu.lock
refuse release . pins
cp package/Kamotsu.lock locked/
printf 'changed' >"$release/$name.evidence/$key"
cp "$release/$name.evidence/$key" "locked/target/release/$name.evidence/"
refuse release . pins
for copy in package locked; do cp witness "$copy/target/release/$name.evidence/$key"; done
cp "$release/$name.ofuda" first
for change in 's/"proved","axioms"/"open","axioms"/' 's/"assumed":0/"assumed":1/' \
              's/"intrinsics":\[\]/"intrinsics":[1]/' 's/"role":"manifest"/"role":"module"/'; do
    sed "$change" first >"$release/$name.ofuda"
    cp "$release/$name.ofuda" "locked/target/release/"
    write_pins
    refuse release . pins
done
sed 's/"original"/"changed"/' first >other
"$bin" goals first other >observed
grep -Fqx '{"added":0,"retained_ids":1,"retired":0,"same_goals":0}' observed
sed 's/"class":/"extra":/' first >missing
refuse goals first missing

if command -v jq >/dev/null; then
    jq -cn 'def fn($name): {name:{name:$name},params:[],body:[],ensures:[],locals:[]};
        {span:1,lemmas:[],types:[{span:2,T:0}],
        fns:([fn("record_batch"),fn("add_room")] + [range(2;18)|fn(tostring)] + [fn("record_room"),fn("last")])}' >prior
    jq -c 'def fn($name): {name:{name:$name}};
        .types[0].span=3 | .lemmas=[1] | .fns[0].body=[1] | .fns[0].locals=[1] | .fns[1].ensures=[1] |
        .fns[18].body=[1] | .fns[18].locals=[1] | .fns[18].params=[1] |
        .fns=(.fns[:18]+[fn("valid_payment"),fn("valid_maintenance"),fn("record_mixed"),.fns[18],fn("mixed_kinds"),.fns[19]])' prior >next
    pin=sha256:$(id core prior)
    "$bin" shared prior next "$pin" >observed
    jq -e --arg ref "$pin" '.reference==$ref and .excluded==["span","lemmas"]' observed >/dev/null
    refuse shared prior next "$core"
    for change in '.types[0].T=false' '.fns[0].body=[]' '.fns[19].name.name="other"' \
                  '.fns[23].params=[1]' 'del(.lemmas)' 'del(.fns[21].body)'; do
        jq -c "$change" next >changed
        refuse shared prior changed "$pin"
    done
fi
echo 'Checked the release inventory, evidence, goal changes and shared Core.'


# Rejoin two independent image and proof observations. Keep all input
# checks here runnable without the historical binaries or solver.
mkdir -p stage/adaptive stage/valid-first evidence/adaptive evidence/valid-first data
study() { "$bin" "study-$1" stage "${2:--}" "${3:--}"; }
deny() { refuse "study-$1" stage "${2:--}" "${3:--}"; }
printf 'word' >raw
body=$(hash <raw)
for file in main.rs timing.rs selfcheck.rs oracles.rs kernel.c kernel.o measure; do
    printf 'fixture' >"data/$file"
done
image=$(hash <data/measure)
cat >stage/pins.json <<EOF
{"builds":{
 "adaptive":{"caller":"earlier","body":"$body","slices":"$image","object":"$image","c_sha256":"$image"},
 "valid-first":{"caller":"candidate","body":"$body","slices":"$image","object":"$image","c_sha256":"$image"},
 "collected":{"body":"$body"}},
 "drivers":{"timing.rs":"$image","selfcheck.rs":"$image","oracles.rs":"$image"},
 "main":{"chain":"$image","slices":"$image"}}
EOF
echo '{"lrat":true,"mutations":true,"replay":false,"delta":false}' >stage/options
echo '["adaptive","valid-first"]' >stage/builds
cat >stage/caller <<EOF
{"images":{
 "earlier":{"image_sha256":"$image","batch_frame":112,"batch_sha256":"$body"},
 "candidate":{"image_sha256":"$image","batch_frame":112,"batch_sha256":"$body"}}}
EOF
echo '{"runs":{"first":{"missed":[]}}}' >stage/timing
echo '{}' >stage/goal_changes
for build in adaptive valid-first; do
    folder=stage/$build
    cp "$release/$name" "$folder/artifact"
    echo "{\"ofuda\":\"$build\",\"artifact\":\"$artifact\"}" >"$folder/release"
    printf '[[1,2],4,["edited"]]' >"$folder/row"
    test "$(study functions "$build")" = '[]'
    for kind in chain slices; do
        study "$kind" "$build" data >"$folder/$kind"
        cp data/measure "$folder/$kind.measure"
        echo '[[8,"776f7264"]]' >"$folder/$kind.code"
    done
    study body "$build" >extracted
    cmp raw extracted
    cat >"$folder/symbolic" <<EOF
{"batch":{"sha256":"$body","frame_bytes":112,"paths":{"1":{"-1":2},"3":{"4":1}}},
 "lrat":{"paths":3,"body":"$body"},"controls":["changed word"]}
EOF
done
study rows - evidence >stage/rows
study report >stage/report
test "$(study gate)" = true
grep -Fq '"source_replay": false' stage/report
grep -Fq '"caller_rebuilt": false' stage/report
# With local tools the report also carries the source replay and the checks
# of the archived image. It never says that the Rust caller was rebuilt.
cp stage/options stage/without
sed 's/"replay":false/"replay":true/' stage/without >stage/options
for build in adaptive valid-first; do
    deny report
    echo '{"locked_files":3}' >"stage/$build/replay"
    for kind in chain slices; do
        printf '{"image_sha256":"%s","object_sha256":"%s","caller_rebuilt":false}' "$image" "$image" >"stage/$build/$kind.image"
    done
done
study report >stage/full
grep -Fq '"source_replay": true' stage/full
grep -Fq '"locked_files": 3' stage/full
test "$(grep -c '"caller_rebuilt": false' stage/full)" = 5
if grep -q relink stage/full; then exit 1; fi
for field in image_sha256 object_sha256; do
    cp stage/valid-first/slices.image stage/kept
    sed "s/\"$field\":\"/&a/" stage/kept >stage/valid-first/slices.image
    deny report
    cp stage/kept stage/valid-first/slices.image
done
mv stage/without stage/options
grep -Fq '"core_row": {' stage/report
grep -Fq '"controls": [' stage/report
echo '{"archives":{"first":{"runs":{"first":{"missed":[]}}},"repeat":{"runs":{"second":{"missed":["changed"]}}}}}' >stage/timing
study report >stage/report
test "$(study gate)" = false
deny pins other
mkdir evidence/extra
deny rows - evidence
rmdir evidence/extra
cp raw stage/body
cp stage/adaptive/release stage/release
echo '[[1],["changed"]]' >stage/sample
study sample-body collected >extracted
cmp raw extracted
study sample collected >reply
grep -Fq ',[1],["changed"]]' reply
echo changed >>stage/body
deny sample-body collected
deny sample collected
echo changed >>data/kernel.c
deny chain adaptive data
deny slices valid-first data
corrupt() {
    cp "stage/$1" saved
    sed "$2" saved >"stage/$1"
    shift 2
    deny "$@"
}
cp stage/adaptive/symbolic original
for edit in 's/"paths":3/"paths":2/' 's/"frame_bytes":112/"frame_bytes":111/' \
            's/"sha256":"/"sha256":"a/' 's/"body":"/"body":"a/'; do
    sed "$edit" original >stage/adaptive/symbolic
    deny report
done
mv original stage/adaptive/symbolic
corrupt valid-first/slices.code 's/776f/076f/' body valid-first
deny report
mv saved stage/valid-first/slices.code
corrupt adaptive/artifact 's/fns/different/' functions adaptive
deny rows - evidence
mv saved stage/adaptive/artifact
corrupt rows 's/"ofuda": "adaptive"/"ofuda": "other"/' report
mv saved stage/rows
corrupt caller 's/"batch_frame":112/"batch_frame":80/' report
mv saved stage/caller
study report >/dev/null
echo changed >stage/adaptive/chain.measure
deny report
echo 'Checked adaptive Core row, image, CPU, proof count and timing bindings.'
