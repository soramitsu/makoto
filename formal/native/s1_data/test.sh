#!/usr/bin/env bash
# Synthetic lock, source set, checker binding and trace controls.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
s1=$here/../../lean/audit/S1
archives=0
if [[ ${1:-} == --archives ]]; then archives=1; shift; fi
if (( $# > 1 )); then echo "usage: $0 [--archives] [S1_DATA]" >&2; exit 2; fi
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
build = "checker"
[[obligation]]
id = "second"
goal = "g2"
[[obligation]]
id = "first"
goal = "g1"
EOF
"$bin" lock lock >manifest
jq -e '.locked == {"first":"g1","second":"g2"} and .toolchain.kernel.version == "3"' manifest >/dev/null
"$bin" checker lock >checker-build.txt
[[ $(cat checker-build.txt) == checker ]] || exit 1
: >empty
reject lock empty
reject checker empty
sed 's/second/first/' lock >bad
reject lock bad
reject checker bad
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

mkdir -p sources/std/text/src sources/toolchain/{commands,nativeproof,obligations}
touch sources/std/{bytes.mkt,unrelated.txt,text/src/module.mkt} sources/toolchain/commands/{build.sh,main.mkt} \
    sources/toolchain/nativeproof/np_check.mkt sources/toolchain/obligations/{ob_items,ob_term}.mkt
(cd sources && find std toolchain -type f -name '*.*' | grep -v unrelated | LC_ALL=C sort) >files
hash=$(shasum -a 256 </dev/null | cut -d' ' -f1)
jq -Rncj --arg hash "$hash" '[inputs|[.,$hash]]' <files >candidate
"$bin" sources sources files >inventory
cmp candidate inventory
"$bin" inventory sources files candidate >inventory
cmp candidate inventory
# A changed, a missing and an additional source, then lists that no build
# script writes: cut short, in another order, with a repeated or a wrong path.
echo changed >sources/toolchain/obligations/ob_term.mkt
reject inventory sources files candidate
rm sources/toolchain/obligations/ob_term.mkt
reject inventory sources files candidate
reject sources sources files
touch sources/toolchain/obligations/ob_term.mkt sources/toolchain/obligations/ob_added.mkt
(cd sources && find std toolchain -type f -name '*.*' | grep -v unrelated | LC_ALL=C sort) >more
reject inventory sources more candidate
grep -v ob_term files >less
reject inventory sources less candidate
grep -v ob_items files >less
reject sources sources less
sort -r files >order
reject sources sources order
sed '$p' files >twice
reject sources sources twice
sed '/ob_items\.mkt$/p' files >repeated
reject sources sources repeated
tr -d '\n' <files >joined
reject sources sources joined
for path in ../std/bytes.mkt /std/bytes.mkt std//bytes.mkt std/./bytes.mkt std/none.mkt 'std/by tes.mkt'; do
    { echo "$path"; cat files; } | LC_ALL=C sort >wrong
    reject sources sources wrong
done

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

# Only the generator input changes between a new run and an archived run.
mkdir identity
echo '{"modules":["A"],"pin":"replace-once"}' > identity/plan
echo '{"A":"current","B":"parent"}' > identity/digests
echo '[["source","revision"]]' > identity/compiler
printf abc > identity/generator
printf vm > identity/DataCertVM.lean
printf 'a replace-once b' > identity/historical
"$bin" inputs identity identity/plan > fresh
jq -e '.lean == {"A":"current"} and .parents == {"B":"parent"} and
    .rust == {"source":"revision"} and
    .harness == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"' fresh >/dev/null
: > identity/generator
reject inputs identity identity/plan
reject published-inputs identity identity/plan < /dev/null
dd if=/dev/zero of=wrong bs=158389 count=1 2>/dev/null
reject published-inputs identity identity/plan < wrong
if [[ $archives == 1 ]]; then
    revision=7013f4fc50477bf059a8e1580c290368852d004ecd16e5a690200cc5077a3b05
    generator() {
        git -C "$here" --no-replace-objects cat-file blob "$revision:formal/lean/audit/S1/data_goal.rs"
    }
    generator | "$bin" published-inputs identity identity/plan > published
    jq -e '.harness == "ddfe7a926b9e4d605e61eb608d4e3672fcf8369a24fdd99c516be6a55afb1064"' published >/dev/null
    jq -S 'del(.harness)' fresh > before
    jq -S 'del(.harness)' published > after
    cmp before after
    { generator; echo; } | reject published-inputs identity identity/plan
    echo 'Verified the published generator and rejected trailing data.'
fi
