#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$work/qualification
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$bin" >&2
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>err || rc=$?
    test "$rc" = 1 && test ! -s partial && test -s err || exit 1
}

printf 'review' >subject
printf 'PE' >image
cat >doc <<'JSON'
{"artifact":"first","base":1,"codegen":{},"core":"pin","toolchain":{"build":"B","kernel":"K","other":1},
"runtime":{"components":[{"digest":"keep"},{"digest":"drop","key":1}]},
"sources":{"files":[{"path":"x","role":"spec","digest":"seal"}]},
"obligations":[{"goal":"first","evidence":{},"inner":{"evidence":"keep"}},{"goal":"last","evidence":2}]}
JSON
"$bin" source console doc subject image image doc >claim
jq -e '.goals==2 and .core=="pin" and .specifications=={"x":"seal"}' claim >/dev/null
refuse source console doc subject subject image doc
refuse source console doc subject image image subject
"$bin" source provider doc subject >provider.json
jq -cjS 'del(.artifact,.base,.codegen,.toolchain.build,.toolchain.kernel,.runtime.components[-1].digest,.obligations[].evidence)' doc >normalized
test "$(jq -r .claims_sha256 provider.json)" = "$(shasum -a256 normalized | cut -d' ' -f1)"
jq '.runtime.components[-1].digest="changed"|.toolchain.build="next"|.obligations[0].evidence="changed"' doc >other
"$bin" source provider other subject | cmp - provider.json
for edit in '.runtime.components[0].digest="changed"' '.obligations|=reverse' '.obligations[0].inner.evidence=0'; do
    jq "$edit" doc >other
    "$bin" source provider other subject >different
    if cmp -s provider.json different; then exit 1; fi
done
for edit in 'del(.toolchain.kernel)' 'del(.obligations[0].evidence)' '.runtime.components=[]'; do
    jq "$edit" doc >other
    refuse source provider other subject
done

cat >proofs <<'JSON'
{"entries":[{"architecture":"a","source_sha256":{},"mutations":true,"provenance":{},"read_theorems":{},"stream_theorems":{},"entries":{"x":{"steps":{"b":2,"a":1}}}},"entry"],
"writes":[{"architecture":"a","source_sha256":{},"report_sha256":"entry","core_theorems":{},"release_theorems":{},"contract_theorems":{},"entries":{"y":{"theorem":"t","mixed_theorem":"m","success_theorem":"s","other":[]}}},"writes"],
"diagnostics":[{"architecture":"a","source_sha256":{},"report_sha256":"entry","core_theorems":{},"release_theorems":{},"contract_theorems":{},"controls":{},"entries":{"z":{"theorem":"d"}}},"diag"]}
JSON
"$bin" proofs proofs >inventory
jq -e '.theorems.entries.cases.x==["a","b"] and .theorems.writes.cases.y=={"theorem":"t","mixed_theorem":"m","success_theorem":"s"} and .reports_sha256.diagnostics=="diag"' inventory >/dev/null
for edit in '.entries[0].extra={}' 'del(.diagnostics[0].controls)' 'del(.writes[0].entries.y.success_theorem)' 'del(.writes)'; do
    jq "$edit" proofs >bad
    refuse proofs bad
done
echo '{"x86_64":[["a","b"],"left"],"aarch64":[["a","b"],"right"]}' >meta
"$bin" reader meta image image >reader.json
jq -e '.reviewed==false and .bound==2 and .reports_sha256.aarch64=="right"' reader.json >/dev/null
refuse reader meta image subject
jq '.aarch64[0]|=reverse' meta >bad
refuse reader bad image image
jq -cn --slurpfile entry claim --slurpfile reader reader.json --slurpfile proofs inventory \
  '{sources:{x86_64:{x:$entry[0]},aarch64:{x:$entry[0]}},counts:{x:2},operator:false,unsigned:true,
    delegated_review:null,manifests:{},reader:$reader[0],proofs:$proofs[0],run_id:null,attempt:null,commit:null}' >request
"$bin" report request >local
jq -e '.goals==2 and .stage=="S0" and .review=="fixture" and .regressions.escape.reviewed==false' local >/dev/null
refuse publish request result
for edit in '.unsigned=false' '.operator=true' '.counts.x=1' '.sources.aarch64.x.core="changed"'; do
    jq "$edit" request >bad
    refuse report bad
done
test ! -e result
jq '.unsigned=false|.operator=true|.run_id="123"|.attempt="1"|.commit="a"*40|
    .manifests=([("inputs","reader","reviewed","provider") as $g|("x86_64","aarch64") as $a|
       {key:($g+"/"+$a),value:("0"*64)}]|from_entries)' request >attested
"$bin" publish attested result >expected
jq -e '.review=="operator" and (.manifests|length)==8' expected >/dev/null
refuse publish attested result
cmp expected result
echo 'Matched source projections, theorem maps, reader goals, report bytes and refusal controls.'
