#!/bin/sh
# No worktree or signing key is needed. These tests supply the tree and
# batch streams directly and separately exercise both signature outcomes.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/revision.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build
    check=$tmp/target/debug/revision
else
    check=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
reject() {
    if "$check" "$@" >unexpected 2>err || [ -s unexpected ] ||
        ! grep -q 'invalid source binding' err; then
        echo "unexpected result for $*" >&2
        cat err >&2
        exit 1
    fi
}
hash() { shasum -a 256 | cut -d' ' -f1; }
file_hash() { printf '%s' "$1" | shasum -a 256 | xxd -r -p; }
source_id() { printf 'makoto.source.v1\000%s' "$1" | hash; }

# Keep the executable first on input and require bytewise path order on
# output. The second record contains a tab in its path and a LF in its data.
a=0123456789abcdef0123456789abcdef01234567
b=abcdef0123456789abcdef0123456789abcdef01
printf '100755 blob %s\tx\tz\000100644 blob %s\tKamotsu.toml\000' "$b" "$a" >tree
printf '%s\n%s\n' "$a" "$b" >expected
"$check" objects tree >actual
cmp expected actual
printf '%s blob 3\nabc\n%s blob 3\nx\ny\n' "$a" "$b" >"batch"
printf '%s\n' "$a" >commit
digest=$(
    {
        printf '100644 Kamotsu.toml\000'
        file_hash abc
        printf '100755 x\tz\000'
        file_hash "$(printf 'x\ny')"
    } | hash
)
printf '{"revision":"%s","sha256":"%s"}\n' "$a" "$digest" >pin
"$check" snapshot tree batch commit pin >snapshot.json
jq -e --arg id "sha256:$(source_id abc)" '.files["Kamotsu.toml"]==$id' snapshot.json >/dev/null
cat tree tree >duplicate
reject objects duplicate
printf '120000 blob %s\tlink\000' "$a" >"link"
reject objects link
head -c 45 batch >short
reject snapshot tree short commit pin
sed 's/abc/abd/g' batch >changed
reject snapshot tree changed commit pin
jq '.sha256 = ("0"*64)' pin > stale
reject snapshot tree batch commit stale
grep -q 'pinned Git source snapshot changed' err
cp batch trailer
printf '\n' >>trailer
reject snapshot tree trailer commit pin
printf '%s\n' "$b" >other
reject snapshot tree batch other pin

# Check both the raw identities and the per-repository source counts.
cat >source <<'JSON'
{"checked_core_sha256":"checked","signed_core_sha256":"signed","ofuda_sha256":"cert",
 "stage":"S0","core":"core","source_tree":"tree","obligations":{"total":3,"proved":3}}
JSON
cat >linked <<'JSON'
{"reference_core_sha256":"checked","core_sha256":"signed","linked_core_entries":3,"linked_generated_entries":1}
JSON
echo '{"same":true}' >transfer
"$check" binding source linked transfer >bound
jq -e '.linked_core_entries==3 and .linked_generated_entries==1 and .transfer.same' bound >/dev/null
reject binding source source transfer
echo '{"kind":"status","message":"accepted"}' >log
jq -n --slurpfile item snapshot.json '
    {toolchain:{build:"frozen"}, codegen:{reproducible:true},
     sources:{files:[{path:"Kamotsu.toml",digest:$item[0].files["Kamotsu.toml"]},
        {path:"dependencies/helper/x\tz",digest:$item[0].files["x\tz"]}]}}' >cert
jq -n --slurpfile pin pin '
    {independent_verifier:["accepted"],sha256:{norito:"signed","norito.ofuda":"cert"},
     stage:"S0",core:"core",source_tree:"tree",summary:{proved:3,total:3},
     rebuild:{reproducible:true},source_files:2,assumptions:[],toolchain_build:"frozen",
     pins:{norito:$pin[0],helper:$pin[0]}}' >receipt
echo '{"helper":null,"norito":null}' >names
"$check" plan receipt names >pins
echo '{"norito":true,"helper":false}' >flags
jq '{norito:.,helper:.}' snapshot.json >snapshots
"$check" qualify bound cert log receipt snapshots flags >report
jq -e --arg digest "$(hash <receipt)" --slurpfile pins pins '
    .pins==$pins[0] and .receipt_sha256==$digest and .matched_git_sources=={helper:1,norito:1}
    and .source_files==2 and .verified_commit_signatures=={helper:false,norito:true}' report >/dev/null
# Exercise the same observation plan used by the index on synthetic Git
# streams. No local repositories, signing keys or network access are used.
mkdir git-fixture stage
export fixture="$tmp"
cat >git-fixture/git <<'SH'
#!/bin/sh
set -eu
test "$1" = -C
case $2 in
    "$fixture/local norito") owner=norito ;;
    "$fixture/helper") owner=helper ;;
    *) exit 1 ;;
esac
shift 2
revision=0123456789abcdef0123456789abcdef01234567
case "$*" in
    "rev-parse --verify $revision^{commit}") cat "$fixture/commit" ;;
    "verify-commit $revision") test "$owner" = norito ;;
    "ls-tree -rz --full-tree $revision") cat "$fixture/tree" ;;
    "cat-file --batch") cmp - "$fixture/expected"; cat "$fixture/batch" ;;
    *) exit 1 ;;
esac
SH
chmod +x git-fixture/git
jq -n --arg helper "$tmp/helper" \
    '{source:{revision_receipt:{repositories:{norito:"local norito",helper:$helper}}}}' >stage/refs
cp bound stage/binding
cp cert stage/ofuda
cp log stage/replay
cp receipt stage/revision
PATH="$tmp/git-fixture:$PATH" bash "$here/observe.sh" "$check" "$tmp/stage" "$tmp"
jq -e --slurpfile report report --slurpfile base bound \
    '.revision_qualification==$report[0] and del(.revision_qualification)==$base[0]' stage/binding >/dev/null
head -n 1 stage/snapshots >short-snapshots
reject join bound cert log receipt short-snapshots stage/signatures
printf 'true\nfalse\n' >wrong-signatures
reject join bound cert log receipt stage/snapshots wrong-signatures
reject jobs receipt names "$tmp"
jq '.source.revision_receipt.repositories.helper="bad\u0000name"' stage/refs >bad-name
reject jobs receipt bad-name "$tmp"

reject plan receipt snapshot.json
jq '.pins.norito.revision="HEAD"' receipt >branch
reject plan branch names
jq '.norito=false' flags >bad
reject qualify bound cert log receipt snapshots bad
jq '.independent_verifier=[]' receipt >bad
reject qualify bound cert log bad snapshots flags
jq '.sources.files[1].path="x\tz"' cert >bad
reject qualify bound bad log receipt snapshots flags
jq '.helper.files["x\tz"]="bad"' snapshots >bad
reject qualify bound cert log receipt bad flags
echo 'Git tree, batch, signed revision, source ownership and replay checks passed'
