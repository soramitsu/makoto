#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    bin=$work/build_identity
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$bin" >&2
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}
# Fixed bytes and argument order captured from the previous independent
# manifest implementation. The host integration separately exercises gh.
printf '%s' '{"inputs":false,"unsigned":false,"run_id":null,"attempt":null,"commit":null}' >flags
test "$("$bin" arguments flags)" = ok
jq '.inputs=true|.unsigned=true' flags >local
test "$("$bin" arguments local)" = ok
jq '.inputs=true|.run_id="123"|.attempt="2"|.commit="abc"' flags >remote
test "$("$bin" arguments remote)" = ok
for change in '.unsigned=true' '.attempt=""' '.commit="abc"'; do
    jq "$change" flags >bad
    refuse arguments bad
    grep -q 'requires --inputs' log
done
for change in '.unsigned=true' '.run_id=null' '.attempt=""' '.commit=null'; do
    jq "$change" remote >bad
    refuse arguments bad
    grep -q -- '--unsigned alone' log
done
ref=$here/reference.json
jq '.manifest | del(.schema,.sha256)' "$ref" > build
jq -cjS . build > expected-id
"$bin" identity build > actual
cmp expected-id actual
jq '.environment={GITHUB_WORKFLOW_REF:"soramitsu/makoto/.github/workflows/kamotsu-package-tests.yml@refs/heads/master",
                 GITHUB_EVENT_NAME:"push",RUNNER_ENVIRONMENT:"github-hosted",RUNNER_OS:"Windows",RUNNER_ARCH:"ARM64"}' build > hosted
"$bin" producer hosted > actual
cmp expected-id actual
jq '.arch="x86_64" | .environment.RUNNER_ARCH="X64" | .environment.GITHUB_EVENT_NAME="workflow_dispatch" |
    .commit=.commit[:40] | .run_id="1"*64' hosted > other
"$bin" producer other > actual
jq -e '.arch=="x86_64" and (.run_id|length)==64 and (.commit|length)==40' actual >/dev/null
for change in '.arch="bad"' '.commit=.commit[:39]' '.commit=.commit[:41]' '.commit=.commit[:63]' \
    '.commit+="0"' '.commit|=ascii_upcase' '.commit=.commit[:63]+"g"' '.run_id="0"' '.attempt="01"' \
    '.run_id="+1"' '.attempt="1\n"' '.environment.GITHUB_EVENT_NAME="pull_request"' \
    '.environment.RUNNER_ENVIRONMENT="self-hosted"' '.environment.RUNNER_OS="Linux"' \
    '.environment.RUNNER_ARCH="X64"' '.environment.GITHUB_WORKFLOW_REF+="x"'; do
    jq "$change" hosted > changed
    refuse producer changed
done
for suffix in exe ofuda json; do printf '%s' "$suffix" > "demo.$suffix"; done
jq '{build:.,files:["demo.ofuda","demo.json","demo.exe"]}' build > request
"$bin" manifest request demo.ofuda demo.json demo.exe > manifest.bin
jq -cjS .manifest "$ref" > expected
cmp expected manifest.bin
# The producer captures the runner's environment and publishes exclusively.
# The consumer must regenerate those bytes from the actual directory.
export GITHUB_WORKFLOW_REF=soramitsu/makoto/.github/workflows/kamotsu-package-tests.yml@refs/heads/master
export GITHUB_EVENT_NAME=push RUNNER_ENVIRONMENT=github-hosted RUNNER_OS=Windows RUNNER_ARCH=ARM64
GITHUB_SHA=$(jq -r .commit build)
export GITHUB_SHA GITHUB_RUN_ID=123 GITHUB_RUN_ATTEMPT=2
mkdir 'export dir' empty
cp demo.* 'export dir/'
"$bin" directory build 'export dir' > actual
cmp expected actual
jq '.repository = "other"' build > foreign
refuse directory foreign 'export dir'
jq '.unexpected = true' build > extended
refuse directory extended 'export dir'
refuse create aarch64 empty
refuse create x86_64 'export dir'
refuse create aarch64 'export dir' extra
(export RUNNER_ENVIRONMENT=self-hosted; refuse create aarch64 'export dir')
(unset GITHUB_RUN_ATTEMPT; refuse create aarch64 'export dir')
mkdir 'export dir/child'
refuse create aarch64 'export dir'
rmdir 'export dir/child'
ln -s demo.exe 'export dir/link'
refuse create aarch64 'export dir'
rm 'export dir/link'
test ! -e 'export dir/provenance.json'
"$bin" create aarch64 'export dir' > actual
cmp expected actual
refuse create aarch64 'export dir'
cmp expected 'export dir/provenance.json'
"$bin" directory build 'export dir' > actual
cmp expected actual
printf 'modified' > 'export dir/demo.ofuda'
"$bin" directory build 'export dir' > changed
if cmp -s changed expected; then exit 1; fi
cmp expected 'export dir/provenance.json'
jq '.files=[]' request > missing
refuse manifest missing
jq '.files[0]=.files[1]' request > duplicate
refuse manifest duplicate demo.ofuda demo.json demo.exe
jq '.files[0]="provenance.json"' request > invalid
refuse manifest invalid demo.ofuda demo.json demo.exe
jq '.name="provenance.json"|.path="/tmp/provenance.json"' build > subject
"$bin" command subject manifest.bin expected > actual
jq -cj .command "$ref" > want
cmp want actual
jq '[{verificationResult:{signature:{certificate:{
       runInvocationURI:"https://github.com/soramitsu/makoto/actions/runs/123/attempts/2",buildTrigger:"push"}},
       statement:{subject:[{name:"provenance.json",digest:{sha256:.digest}}]}}}]' "$ref" > verified
test "$("$bin" check subject manifest.bin verified)" = "$(jq -r .digest "$ref")"
for change in '.[0].verificationResult.signature.certificate.runInvocationURI+="1"' \
    '.[0].verificationResult.signature.certificate.buildTrigger="pull_request"' \
    '.[0].verificationResult.statement.subject[0].digest.sha256="other"' \
    '.[0].verificationResult.statement.subject[0].name="windows-qualification.json"' \
    '.[0].verificationResult.statement.subject[1]={}' '[]'; do
    jq "$change" verified > bad
    refuse check subject manifest.bin bad
done
jq '.name="windows-qualification.json"' subject > report
refuse check report manifest.bin verified
jq '.[0].verificationResult.statement.subject[0].name="windows-qualification.json"' verified > final
test "$("$bin" check report manifest.bin final)" = "$(jq -r .digest "$ref")"
for suffix in exe ofuda json; do
    printf 'modified' > "demo.$suffix"
    "$bin" manifest request demo.ofuda demo.json demo.exe > rebuilt
    refuse command subject manifest.bin rebuilt
    refuse check subject rebuilt verified
    printf '%s' "$suffix" > "demo.$suffix"
done
echo 'Matched Windows manifest bytes, producer, verification command and exact attested subject.'
