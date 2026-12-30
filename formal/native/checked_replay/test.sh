#!/bin/sh
# Use small observations to check the interface on any host. The full
# Darwin build invokes the linked checker and independent proof workers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/checked-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    tool=$work/target/debug/checked_replay
elif [ "$#" -eq 1 ]; then
    tool=$(realpath "$1")
else
    echo 'usage: test.sh [DRIVER]' >&2
    exit 2
fi
cd "$work"
refuse() {
    if "$tool" "$@" >partial 2>errors || [ -s partial ] || [ ! -s errors ]; then
        echo "unexpected checked replay output for $1" >&2
        exit 1
    fi
}
digest() { shasum -a 256 | cut -d ' ' -f1; }
framed() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | digest; }

"$tool" options build --out 'output folder' >./build
jq -e '. == {"out":"output folder"}' build >/dev/null
refuse options build --out x --image y
refuse options verify --out x
refuse options verify --out x --image y --policy z
refuse options verify --out x --image y --reviews z
refuse options verify --out x --image y --benchmark-log timings
"$tool" options verify --out x --image y --policy z --reviews folder \
    --benchmark-log log --benchmark-image exe --require-entries >./options

mkdir diagnostics source rebuild proofs-a
printf 'mainhashmain' >candidate.dylib
cat >index.json <<'JSON'
{"functions":[[100,0,4]],"text":1,"symbols":[[0,4,100,1],[4,8,200,1],[8,12,300,2]]}
JSON
echo '[[0,100]]' >entries
cat >rebuild/library.core.json <<'JSON'
{"fns":[{"name":{"module":"m","name":"entry"},"public":true,"test":false,"intrinsic":null},
        {"name":{"module":"m","name":"primitive"},"public":false,"test":false,"intrinsic":"op"}]}
JSON
printf '{"summary":{"count":2}}\n' >source/norito.ofuda
cp source/norito.ofuda proofs-a/
printf 'artifact\n' >proofs-a/norito.core
core=$(framed core proofs-a/norito.core)
cert=$(framed ofuda proofs-a/norito.ofuda)
printf '{"source_certificate":"sha256:%s","canonical_core":"sha256:%s"}' "$cert" "$core" >rebuild/build.json
cp rebuild/build.json proofs-a/
printf 'measurements' >proofs-a/string.log
timing=$(digest <proofs-a/string.log)
cat >samples <<JSON
{"results":{"z":[{"name":"m::entry"}],"a":[]},"flow":{},"blocks":{},
 "benchmark":{"timings":{"log_sha256":"$timing"}},"adapter":{},"portable":{},
 "faults":{"blocks":[3],"message":"complete"}}
JSON
jq 'del(.adapter)' samples >observations
refuse prepare
cp samples observations
"$tool" prepare
jq -e '.labels==["z","a"] and .groups==[[{"name":"m::entry"}],[]] and
       .fns==[{"module":"m","name":"entry"},null] and .bound==[[0,100]]' packet >/dev/null
jq -e '.symbols==[[200,"hash"]] and .fn_names==["entry","primitive"] and
       .obligations.count==2 and .flags==[[true,false],[false,false]]' details >/dev/null
jq -e '.blocks==[3]' diagnostics/diagnostics.json >/dev/null

echo '{"states":{"open":1},"all_core_entries_checked":false,"whole_package_functional_refinement":false}' >inventory.json
echo 'Lean 4.30.0' >lean-version
echo '{"z":"1","a":"2"}' >before
echo '{"a":"2","z":"changed"}' >after
refuse receipt proofs-a
echo '{"a":"2","z":"1"}' >after
echo 'changed' >>proofs-a/string.log
refuse receipt proofs-a
printf 'measurements' >proofs-a/string.log
echo 'changed' >>proofs-a/norito.ofuda
refuse receipt proofs-a
cp source/norito.ofuda proofs-a/
echo 'changed' >>proofs-a/norito.core
refuse receipt proofs-a
printf 'artifact\n' >proofs-a/norito.core
refuse receipt source
"$tool" receipt proofs-a >coverage
manifest=$(printf '{"a": "2", "z": "1"}' | digest)
jq -e --arg pin "$manifest" '.proof_directory=="proofs-a" and .states.open==1 and
       .verification_sources_sha256==$pin and .lean_version=="Lean 4.30.0"' coverage >/dev/null
test "$("$tool" states)" = '{"open": 1}'
refuse gate
echo '{"require-complete":true}' >options
refuse gate
echo '{}' >options
"$tool" gate
echo 'Checked the linked inventory inputs, archive identities, source manifest and completion gates.'
