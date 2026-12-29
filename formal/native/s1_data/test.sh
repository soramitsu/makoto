#!/usr/bin/env bash
# Synthetic lock, source set, checker binding and trace controls.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
s1=$here/../../lean/audit/S1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $# == 0 ]]; then
    bin=$(sh "$s1/service_build.sh" s1_data "$work/build")
else
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$work"
reject() {
    local rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    [[ $rc == 1 && ! -s partial ]]
}

mkdir -p test/src
"$bin" package "$here/templates" product test
cmp test/src/main.mkt "$here/templates/product.mkt.in"
grep -Fqx 'name = "product"' test/Kamotsu.toml
reject package "$here/templates" product test
reject package "$here/templates" ../other test
printf 'body\n' >line
printf body >expected
"$bin" emitted line >core
cmp core expected
cat >lock <<'EOF'
lock = 1
[toolchain]
makoto = "0.1.0"
build = "compiler"
prelude = "prelude"
portfolio = "linear-elimination/3"
ukehi_rules = 1
saniwa_profile = "makoto-linear/3"
[toolchain.kernel]
name = "makoto-linear"
version = "3"
build = "compiler"
[[obligation]]
id = "second"
goal = "g2"
[[obligation]]
id = "first"
goal = "g1"
EOF
"$bin" lock lock >manifest
jq -e '.locked == {"first":"g1","second":"g2"} and .toolchain.kernel.version == "3"' manifest >/dev/null
sed 's/second/first/' lock >bad
reject lock bad
sed 's/ukehi_rules = 1/ukehi_rules = 2/' lock >bad
reject lock bad

mkdir trace
echo '{"kernel":{"a":1},"extra":1,"id":"g","digest":"d","selector":"bounds","expected":{},"mixedSource":{},"goal":{},"statement":"s","definitions":"d","branches":[],"weights":[],"calls":[]}' >raw
"$bin" trace raw trace >kept
jq -e 'length == 11 and .id == "g" and (has("extra") or has("kernel") | not)' kept >/dev/null
[[ $(cat trace/kernel) == '{"a":1}' ]] || exit 1
mkdir broken
jq 'del(.weights)' raw >bad
reject trace bad broken
echo '{"a":1,"b":2}' | tr -d '\n' >sample
printf '{"b":2,"a":1}\nlean\n' >observed
"$bin" observation sample observed
printf '{"a":1}\nlean\n' >observed
reject observation sample observed

mkdir -p sources/crates/{ukehi/src,kamotsu/src/native_proof} sources/std/text/src
touch sources/crates/ukehi/src/{symex,scope}.rs sources/crates/kamotsu/src/native_proof/mod.rs
touch sources/std/text/src/module.mkt sources/std/unrelated.txt
(cd sources && find crates std -type f -print0) >files
hash=$(shasum -a 256 </dev/null | cut -d' ' -f1)
jq -ncj --arg hash "$hash" '(["crates/kamotsu/src/native_proof/mod.rs","crates/ukehi/src/scope.rs",
    "crates/ukehi/src/symex.rs","std/module.mkt"]|map([.,$hash]))+[["rustc","synthetic"]]' >candidate
"$bin" inventory sources files candidate >inventory
cmp candidate inventory
echo changed >sources/crates/ukehi/src/symex.rs
reject inventory sources files candidate

echo '{"add_at":5,"add_product":6,"greater":7,"contradiction":8}' >ids.json
printf 'def actual := 0\n' >Matched.lean
"$bin" matched . "$here/templates" >proof
grep -Fqx 'def actual := 0' proof
sed 's/5/6/' ids.json >bad
mv bad ids.json
reject matched . "$here/templates"
echo 'Matched compiler inventory, proof lock, exported trace and checker declaration. Rejected changed bindings.'

# A partial VM trace must never satisfy the release comparison.
mkdir -p neg/src
"$bin" negative "$here/templates" twice neg
grep -Fq 'ensures result == 2 * n + 1' neg/src/main.mkt
printf 'open obligation \x60x\x60\nopen obligation \x60x\x60\n' >diagnostics
"$bin" left-open x diagnostics >open
grep -Fqx 'The compiler leaves x open' open
printf 'open obligation \x60y\x60\n' >>diagnostics
reject left-open x diagnostics

cat >chain <<'EOF'
[{"id":"main::bump#x","selector":"direct"},{"id":"main::twice#y","selector":"direct"},
 {"id":"main::down#z","selector":"bounds"}]
EOF
"$bin" transcript chain chain >want
grep -Fqx 'down.2 the goal of Ukehi, bounds, another selector' want
jq 'reverse' chain >bad
reject transcript chain bad
jq 'del(.[1])' chain >bad
reject transcript chain bad
reject transcript product chain
printf 'down.2 the goal of Ukehi, bounds, another selector\n  details\nproblem\n' >actual
"$bin" differences want actual >rows
[[ $(cat rows) == '["problem"]' ]] || exit 1
reject differences want want

echo '{"weights":[[0,3,-1]]}' >receipt
"$bin" alter OtherWeight receipt >changed
[[ $(cat changed) == '{"weights":[[0,4,-1]]}' ]] || exit 1
"$bin" alter ReverseWeight receipt >changed
[[ $(cat changed) == '{"weights":[[-1,3,0]]}' ]] || exit 1
echo '{"weights":[[0,0]]}' >receipt
reject alter OtherWeight receipt
reject alter ReverseWeight receipt
printf 'a\nb\nc\n(le i0 v12)\n' >goals
"$bin" alter OtherTerm goals >changed
grep -Fqx '(lt i0 v12)' changed
reject alter OtherTerm changed

plan=$here/templates/cert.json
controls=$here/templates/controls.json
"$bin" controls "$controls" >cases
"$bin" answers "$controls" >answers
[[ $(wc -l <cases) -eq 33 && $(wc -l <answers) -eq 33 ]] || exit 1
printf 'DataCertSteps\nDataCertCalls\nDataCertMoves\n' >affected
printf 'DataCertCalls\nDataCertSteps\nDataCertQuick\n' >required
"$bin" path "$plan" affected required >route
printf 'DataCertSteps\nDataCertCalls\n' >route.expected
cmp route.expected route
printf 'def base : List UInt8 := unpack 32 0xa6\n' >data
"$bin" flip OtherBase data "$plan" >changed
grep -Fqx 'def base : List UInt8 := unpack 32 0xa7' changed
reject flip OtherFile data "$plan"
reject pinned "$plan" data
echo 'Matched ordered VM questions and mutation routes. Rejected changed releases, diagnostics and control sites.'
