#!/bin/sh
# Use the original Lean projection and the independent grouped-report cases.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/grouped_project
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then echo "unexpected success $*" >&2; exit 1; fi
    test ! -s out
    if [ -n "$reason" ]; then test "$(cat err)" = "$reason"; fi
}
fixtures=$here/fixtures
plan=$here/prints.json
catalog=$here/../study_reports/plan.json
links=$here/../grouped_reports/fixtures
cd "$dir"
gzip -dc "$fixtures/checked.lean.gz" >checked
gzip -dc "$fixtures/modules.json.gz" >modules
cp "$fixtures/words.lean.txt" words
cp "$fixtures/pins.json" pins
"$bin" project "$here/.." "$plan" "$catalog" checked pins words words words words >sources
test "$(digest sources)" = 8ac95f8a915525546e412ba725deebfc07708bb479c844380fd6f093d46ea012
"$bin" lean "$fixtures/version.txt" modules "$plan" >proof
"$bin" archive proof >archived
test "$(digest archived)" = dda95229e87525b7fd0aab76e15f93cbb33d9afcac97e021f4bd387d0867c40c
jq -e '.reports==161 and (.modules|length)==15' archived >/dev/null
jq 'del(.BlockedLoop)' modules >missing
reject '' lean "$fixtures/version.txt" missing "$plan"
reject 'changed reconciliation Core' core modules
reject 'changed grouped source' source . proof words
reject 'different checked Core expressions' project "$here/.." "$plan" "$catalog" words pins words words words words
reject 'different linked helper instructions' project "$here/.." "$plan" "$catalog" checked pins words checked words words
jq 'reverse' pins >rev
reject 'different helper image' project "$here/.." "$plan" "$catalog" checked rev words words words words

for kind in chain slices; do
    "$bin" requests "$kind" >requests.json
    gzip -dc "$links/$kind.synthetic.gz" >all
    jq -e --slurpfile req requests.json '
      (.paths|keys)==($req[0][0]|sort) and
      (del(.paths,.links)|keys)==($req[0][1]|sort)' all >/dev/null
    jq -c 'del(.links)' all >reports
    jq -c '.links[0]' all >first
    jq -c '.links[1]' all >second
    "$bin" bind reports first second >combined
    jq -cS . all >expected
    printf '\n' >>combined
    cmp expected combined
    reject '' bind all first second
done
reject '' requests extra
"$bin" summary proof proof "$links/chain-summary.json" "$links/slices-summary.json" >summary.json
"$bin" display summary.json >shown
jq -e '.lean_reports==161 and .chain.words==2428 and .slices.words==1949' shown >/dev/null

# Private image catalog for the link reader alone. Keep the two Rust
# pins, caller and suffix sizes, frame and paired-link checks intact.
printf 'synthetic' >image
pin=$(digest image)
jq -cn --arg pin "$pin" '{images:[{chain:$pin},{chain:$pin}]}' >test-catalog
dd if=/dev/zero of=caller bs=1688 count=1 2>/dev/null
dd if=/dev/zero of=suffix bs=6108 count=1 2>/dev/null
jq -cn --arg pin "$pin" '["chain",0,100,200,1088,{after:{image_sha256:$pin,rust_sha256:"8f3aec809a6cbe9f0454a175dae93fc1f0e8af638d24f00248f7881762a1aba8"}}]' >info
"$bin" link test-catalog info image caller suffix >result
jq -e --arg a "$(digest caller)" --arg b "$(digest suffix)" '.hashes=={batch:$a,scalar:$b} and .entry==100' result >/dev/null
jq -c '.[1]=1 | .+[{sections:16}]' info >rebuild
"$bin" link test-catalog rebuild image caller suffix >result
jq -e '.comparison.sections==16' result >/dev/null
reject 'changed grouped image' link "$catalog" info image caller suffix
jq '.[4]=1087' info >bad
reject 'incorrect stack depth' link test-catalog bad image caller suffix
jq '.[5].after.rust_sha256="wrong"' info >bad
reject 'wrong comparison' link test-catalog bad image caller suffix
reject '' link test-catalog info image caller caller
echo 'Checked 15 Lean modules, 161 theorem reports, both grouped plans and the link bindings.'
