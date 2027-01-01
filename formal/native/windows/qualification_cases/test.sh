#!/bin/sh
# Reproduce signed and unsigned qualification controls locally. All
# manifest, approval and PE bytes here are fixtures, never release data.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
root=$(CDPATH='' cd "$win/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/windows-qualification.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
build() {
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$win/$1" "$tmp/$1" >&2 || return 1
    printf '%s\n' "$tmp/$1"
}
case $# in
    0) tool=$(build qualification_cases) ;;
    1) tool=$(realpath "$1") ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
checks=${MAKOTO_QUALIFICATION:-$(build qualification)}
reader=${MAKOTO_REPORT_CHECKS:-$(build report_checks)}
producer=${MAKOTO_BUILD_IDENTITY:-$(build build_identity)}
seals=${MAKOTO_RECEIPT_CHECKS:-$(build receipt_checks)}
plans=${MAKOTO_PROJECTION:-$(build projection)}
# The command hosts below run these same executables.
export MAKOTO_QUALIFICATION="$checks" MAKOTO_REPORT_CHECKS="$reader" MAKOTO_BUILD_IDENTITY="$producer"
export MAKOTO_RECEIPT_CHECKS="$seals" MAKOTO_PROJECTION="$plans"
export MAKOTO_WINDOWS_TOOLS="${MAKOTO_WINDOWS_TOOLS:-$tmp/tools}"
reject() {
    if "$@" >partial 2>errors || [ -s partial ] || [ ! -s errors ]; then
        echo "unexpected Windows qualification output from $1" >&2
        exit 1
    fi
}
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }
# Recheck the producer environment, exclusive publication, original
# manifest bytes, exact gh invocation and returned run attestation.
sh "$win/build_identity/test.sh" "$producer"
mkdir "$tmp/job"
cd "$tmp/job"

# Exercise the remaining process adapter too. Supply a verified manifest
# with no ZIP releases. The successful attestation must reach the group
# inventory check, while failure must stop before that check.
ref=$win/build_identity/reference.json
mkdir exported commands
for suffix in exe ofuda json; do printf '%s' "$suffix" >"exported/demo.$suffix"; done
commit=$(jq -r '.manifest.commit' "$ref")
(
    export GITHUB_WORKFLOW_REF=soramitsu/makoto/.github/workflows/kamotsu-package-tests.yml@refs/heads/master
    export GITHUB_EVENT_NAME=push RUNNER_ENVIRONMENT=github-hosted RUNNER_OS=Windows RUNNER_ARCH=ARM64
    export GITHUB_SHA="$commit" GITHUB_RUN_ID=123 GITHUB_RUN_ATTEMPT=2
    "$producer" create aarch64 exported >manifest
)
test "$(digest exported/provenance.json)" = "$(jq -r .digest "$ref")"
jq '.command[3]=$file | .command' --arg file "$PWD/exported/provenance.json" "$ref" >commands/args
jq '[{verificationResult:{signature:{certificate:{
       runInvocationURI:"https://github.com/soramitsu/makoto/actions/runs/123/attempts/2",buildTrigger:"push"}},
       statement:{subject:[{name:"provenance.json",digest:{sha256:.digest}}]}}}]' "$ref" >commands/reply
cat >commands/gh <<'TEST'
#!/bin/sh
set -eu
here=$(dirname "$0")
printf '%s\n' called >>"$here/log"
jq -ne --slurpfile args "$here/args" '$args[0] == $ARGS.positional' --args -- gh "$@" >/dev/null
if [ -e "$here/deny" ]; then exit 1; fi
cat "$here/reply"
TEST
chmod +x commands/gh
check_host() {
    reject env PATH="$PWD/commands:$PATH" sh "$win/release_bundle.sh" aarch64 reviewed \
        --run-id 123 --attempt 2 --commit "$commit" --inputs exported
}
check_host
grep -q 'wrong release inventory' errors
touch commands/deny
check_host
grep -q 'gh attestation verify returned exit status 1' errors
printf 'modified' >exported/demo.json
check_host
grep -q 'differ from the attestation manifest' errors
mkdir exported/extra
check_host
grep -q 'unexpected entry' errors
test "$(wc -l <commands/log)" -eq 2

for action in --output --verify; do
    if sh "$win/compare_targets.sh" --qualify --inputs . --run-id 123 --attempt 1 \
        --commit 123 "$action" windows-qualification.json >partial 2>errors; then exit 1; fi
    tail -n 1 errors | grep -q -- --proofs
done

# Bind a subject to the checked-in mask specification. Exclude the
# archive-specific metadata and preserve the two ordered obligations.
printf 'subject' >subject
echo '{"paths":{"src/mask.spec.mkt":0}}' >paths
spec=$root/examples/mask/src/mask.spec.mkt
"$seals" records paths "$spec" >./records
for arch in aarch64 x86_64; do
    printf '%s' "$arch" >"$arch.exe"
    jq -cj --arg a "$arch" '{artifact:$a, base:$a, codegen:$a, core:"same", toolchain:{build:$a,kernel:$a},
       edition:"2027", sources:{files:.sources}, interfaces:.interfaces,
       obligations:[{goal:"a",evidence:$a},{goal:"b",evidence:$a}]}' records >"$arch.ofuda"
    "$seals" seals paths "$arch.ofuda" "$spec" >/dev/null
    "$checks" source console "$arch.ofuda" subject "$arch.exe" "$arch.exe" "$arch.ofuda" >"$arch.claim"
done
cmp x86_64.claim aarch64.claim
cp "$spec" altered
printf '\n' >>altered
reject "$seals" seals paths aarch64.ofuda altered
{ printf 'makoto.source.v1\000'; cat "$spec"; } >framed
test "$(jq -r '.specifications["src/mask.spec.mkt"]' aarch64.claim)" = "sha256:$(digest framed)"
reject "$checks" source console aarch64.ofuda subject aarch64.exe altered aarch64.ofuda
reject "$checks" source console aarch64.ofuda subject aarch64.exe aarch64.exe altered

jq -cn --slurpfile claim aarch64.claim \
    '{sources: {aarch64:{mask:$claim[0]},x86_64:{mask:$claim[0]}}, counts:{mask:2}, operator:false, unsigned:false,
      delegated_review:null, reader:{reviewed:false}, proofs:{checked:true}, run_id:"123", attempt:"2", commit:("0"*64),
      manifests:([("inputs","reader","reviewed","provider") as $g | ("x86_64","aarch64") as $a |
                 {key:($g+"/"+$a), value:"digest"}] | from_entries)}' >request
compare_claims() {
    jq --slurpfile candidate difference '.sources.aarch64.mask=$candidate[0]' request >changed
    reject "$checks" report changed
    grep -q 'differ across targets' errors
}
for edit in '.core="other"' '.obligations|=reverse'; do
    jq "$edit" aarch64.ofuda >edited
    "$checks" source console edited subject aarch64.exe aarch64.exe edited >difference
    compare_claims
done
"$checks" source console aarch64.ofuda altered aarch64.exe aarch64.exe aarch64.ofuda >difference
compare_claims
"$checks" report request >fixture.json
jq -e '.schema=="makoto.windows.qualification.v3" and .regressions=={"escape":{"reviewed":false}} and
       .goals==2 and .stage=="S0" and .proofs=={"checked":true} and .review=="fixture"' fixture.json >/dev/null
jq '.operator=true' request >operator
"$checks" report operator >operator.json
jq -e '.review=="operator" and (.manifests|length)==8' operator.json >/dev/null
jq '.unsigned=true | .manifests={}' request >unsigned
"$checks" report unsigned >local.json
jq -e '.manifests=={}' local.json >/dev/null
jq '.operator=true' unsigned >changed
reject "$checks" report changed
grep -q attestation errors

# Compare the native delegated scope to the independent approval reader.
# Mutate the review set and policy text in a private checkout.
reviews=$root/scripts/windows-reviews
pin=$("$tool" scope "$reviews")
MAKOTO_WINDOWS_DELEGATED_REVIEW=$pin sh "$win/approval.sh"
jq --arg pin "$pin" '.delegated_review=$pin' request >delegated
"$checks" report delegated >delegated.json
jq -e '.review=="delegated"' delegated.json >/dev/null
jq --arg pin "$pin" '.delegated_review=$pin' unsigned >changed
reject "$checks" report changed
grep -q attestation errors
mkdir scope
cp -R "$reviews/policies" "$reviews/"*signatures.json scope/
jq '.reviewer="other"' "$reviews/signatures.json" >scope/signatures.json
bad=$("$tool" scope scope)
test "$bad" != "$pin"
reject env MAKOTO_WINDOWS_DELEGATED_REVIEW="$bad" sh "$win/approval.sh"
grep -q 'approved scope' errors
cp "$reviews/signatures.json" scope/
printf '\n' >>scope/policies/echo.toml
bad=$("$tool" scope scope)
test "$bad" != "$pin"
reject env MAKOTO_WINDOWS_DELEGATED_REVIEW="$bad" sh "$win/approval.sh"
grep -q 'approved scope' errors
mv scope/policies/echo.toml hidden
reject "$tool" scope scope

echo '{"x86_64":[["a","b"],"left"],"aarch64":[["a","b"],"right"]}' >claims
"$checks" reader claims subject subject >reader-result
jq -e '.reviewed==false and .reports_sha256=={"x86_64":"left","aarch64":"right"}' reader-result >/dev/null
reject "$checks" reader claims subject altered
jq '.aarch64[0]|=reverse' claims >changed
reject "$checks" reader changed subject subject

# The two archives contain six reports and 616 Lean source files.
cp "$here/cases.json" .
cp "$win/report_checks/module-names.json" .
"$plans" --plan reader >reader-plan
"$plans" --plan writer >writer-plan
echo '{"mode":"archive"}' >archive
lean=$root/formal/lean
read_packet() {
    "$reader" ../archive "$lean/lean-toolchain" "$1" >"$1.packet"
}
for arch in x86_64 aarch64; do
    mkdir -p "$arch/entries" "$arch/writes" "$arch/diagnostics"
    cp cases.json module-names.json "$arch/"
    cp writer-plan "$arch/writer"
    cp reader-plan "$arch/reader"
    cd "$arch"
    jq -cn --arg a "$arch" '{arch:$a,run_id:"123",attempt:"2",commit:("a"*64)}' >inputs
    "$producer" identity inputs >build
    jq --arg digest "$(digest "../$arch.exe")" '.manifest_sha256=$digest' build >origin
    for kind in entries writes diagnostics; do
        "$tool" build "$kind" "$win"
        read_packet "$kind"
        "$tool" modules "$kind" >./modules
        test "$("$reader" modules "$win" "$lean/audit/NativeProof/CoreJson.lean")" = ok
        if [ "$kind" != entries ]; then
            "$tool" schedule "$kind" >./schedule
            test "$("$reader" schedule)" = ok
        fi
    done
    "$tool" inputs entries >expected
    test "$("$checks" inputs expected entries/results.json)" = true
    jq '.counts.pair=19' expected >changed
    reject "$checks" inputs changed entries/results.json
    grep -q inventory errors
    jq '.origin.manifest_sha256=("0"*64)' expected >changed
    reject "$checks" inputs changed entries/results.json
    grep -q producer errors
    "$tool" reports >packets
    "$checks" proofs packets >./proofs
    jq -e '.theorems.entries.read_theorems.pair=="pair_read_entry"' proofs >/dev/null
    for kind in entries writes diagnostics; do
        test "$(jq -r --arg k "$kind" '.reports_sha256[$k]' proofs)" = "$(digest "$kind/results.json")"
    done
    jq -es '.[0].theorems.writes.contract_theorems==.[1].contract and
            .[0].theorems.diagnostics.contract_theorems==.[2].contract' proofs writer reader >/dev/null
    cd ..
done
"$tool" pair >./pair
test "$("$reader" pair)" = ok
cd aarch64
report=diagnostics/results.json
cp "$report" original
printf '\n' >>"$report"
read_packet diagnostics
"$tool" reports >packets
"$checks" proofs packets >moved
if cmp -s proofs moved; then exit 1; fi
for edit in '.contract_theorems={"pair":"pair_core"}' '.report_sha256=("0"*64)'; do
    jq "$edit" original >"$report"
    read_packet diagnostics
    "$tool" schedule diagnostics >changed
    reject "$reader" changed
done
jq '.extra_theorems={}' original >"$report"
read_packet diagnostics
"$tool" reports >packets
reject "$checks" proofs packets
sed 's/}$/,"contract_theorems":{}}/' original >"$report"
reject "$reader" ../archive "$lean/lean-toolchain" diagnostics
grep -q duplicate errors
cp original "$report"
printf 'changed' >diagnostics/SourceContracts.lean
reject "$reader" ../archive "$lean/lean-toolchain" diagnostics
grep -q 'proof sources' errors
echo 'Matched the qualification reports for both Windows targets and rejected changed inputs, proofs and reviews.'
