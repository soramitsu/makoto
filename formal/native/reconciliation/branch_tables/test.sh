#!/bin/sh
# Synthetic branch tables, parser observations and axiom reports.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/branch_tables
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

models=$fixtures/models.json
"$bin" plan >plan
test "$(digest plan)" = 8b41eff7ddd4d5de4336444349ca54a8ac65e1a2ff94a16a12702512dab9f1ba
"$bin" models "$models" >BranchObserved.lean
test "$(digest BranchObserved.lean)" = c4fc87d8cff90315d5dca3387334ca1b2e076522ff6ebee045c42ed1a31aded5
"$bin" challenge "$models"
sed 's/"prior"/"other"/' "$models" >bad
reject 'missing version' models bad
sed 's/63,64,false/62,64,false/' "$models" >bad
reject 'branch translation changed' models bad
sed 's/63,64,false/63,64,0/g' "$models" >bad
reject 'invalid address row' models bad
sed 's/"reset":true/"reset":false/g' "$models" >bad
reject 'wrong branch writes' models bad
sed 's/63,64,false/63,64,true/g' "$models" >bad
reject 'incorrect address extension' models bad

probes=$fixtures/probes.json
test "$("$bin" probe "$probes")" = ok
sed 's/268435519/0/' "$probes" >bad
reject 'unexpected C probe snapshot' probe bad
sed 's/"initial":9/"initial":0/' "$probes" >bad
reject 'unexpected C probe aligned' probe bad
reports=$fixtures/reports.json
test "$("$bin" reports "$reports")" = ok
sed 's/combined/fake/' "$reports" >bad
reject 'missing theorem combined' reports bad
sed 's/propext/sorryAx/g' "$reports" >bad
reject 'missing theorem plain' reports bad
sed 's/propext, Quot.sound/Quot.sound, propext/g' "$reports" >bad
reject 'missing theorem project' reports bad
sed 's/"BranchChecked":"/"BranchChecked":"warning\\n/' "$reports" >bad
reject 'unexpected replay output BranchChecked' reports bad
sed 's/BranchObserved/OtherModule/' "$reports" >bad
reject 'changed report modules' reports bad

gzip -dc "$fixtures/controls.json.gz" >live
gzip -dc "$fixtures/archive.json.gz" >archive
"$bin" controls live
"$bin" controls archive
sed 's/112/132/' live >bad
reject 'unexpected branch outcomes' controls bad
sed 's/hint/write/' live >bad
reject 'unexpected hint events' controls bad
sed 's/true,true,null/false,true,null/' live >bad
reject 'accepted malformed C' controls bad
sed 's/5352/4096/' archive >bad
reject 'changed branch archive' controls bad

# Compare the archived projection with a source set and cold replay.
# MemoryCallsControls must be the sole module outside the execution closure.
jq -n 'def names($n): reduce range($n) as $i ({}; .["M\($i)"]=null);
       {trajectory:names(809), reports:names(809), sources:{A:"checked"},
        modules:(names(826)+{MemoryCallsControls:null}), reachable:names(826)}' >dependencies
jq -n '{sources:{A:"checked"},controls:([range(14)]+["false-identity"])}' >record
jq -n '[range(1308)]' >cases
test "$("$bin" replay record dependencies cases)" = ok
jq '.reports.extra=null' dependencies >bad
reject 'unexpected module list' replay record bad cases
for edit in 'del(.modules.MemoryCallsControls)' 'del(.reachable.M1)' '.reachable=.modules'; do
    jq "$edit" dependencies >bad
    reject 'combined dependency closure' replay record bad cases
done
jq '.sources.A="edited"' record >bad
reject 'changed branch module' replay bad dependencies cases
for edit in '.controls=.controls[1:]' '.controls[14]="wrong"'; do
    jq "$edit" record >bad
    reject 'missing negative controls' replay bad dependencies cases
done
jq '.[1:]' cases >bad
reject 'unexpected branch cases' replay record dependencies bad
jq '[.,.]' "$reports" >both
test "$("$bin" cold both)" = ok
jq '.[1].BranchChecked+="warning"' both >bad
reject 'changed proof reports' cold bad
echo 'Checked the 827-module inventory and exact branch logs.'
