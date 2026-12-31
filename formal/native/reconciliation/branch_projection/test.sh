#!/bin/sh
# Select the branch functions of a synthetic model and check a synthetic
# projection report. The expected values come from the Python reader.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
elif [ -n "${MAKOTO_DRIVER:-}" ]; then
    sh "$here/../../toolchain.sh" --ordinary "$MAKOTO_DRIVER" "$here" "$work/branch_projection" >&2
    bin=$work/branch_projection
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/branch_projection
fi
cd "$work"
cp "$here"/fixtures/* .
count=0
accept() {
    expected=$1
    shift
    test "$("$bin" "$@")" = "$expected" || { echo "different answer: $*" >&2; exit 1; }
    count=$((count+1))
}
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason" || { echo "different refusal: $(cat err)" >&2; exit 1; }
    count=$((count+1))
}

# A renamed parameter goes back to its older generated name.
jq -j '.[1].AddrTop[1]' manifest.json >header
signature() {
    { sed "$1" header; printf '\n{\n  %s(zcbz3801);\n}' "$2"; } >body
}
signature s/zcbz3776/zcbz3801/ foo
accept "$(cat header; printf '\n{\n  foo(zcbz3776);\n}')" signature AddrTop header body
signature '' foo
accept "$(cat body)" signature AddrTop header body
reject 'unexpected signature BranchTo' signature BranchTo body body
signature s/zcbz3776/zcbz3801/ zcbz3776
reject 'formal collision' signature AddrTop header body
signature 's/zcbz3776/zcbz3801/;s/bool/unit/' foo
reject 'changed formal type AddrTop' signature AddrTop header body

# Only the sixth label number is read here. It names the reset guard.
echo '[[["h"],["r"]],[0,0,0,0,0,7,0,0,0,0]]' >tokens
target() { "$bin" select manifest.json "$2" >selected && "$bin" target "$1" selected tokens "$2"; }
target new model.c | jq -cS . | cmp - parts.json
test "$(jq -r .owner selected)" = z__Fetch
sed -e '/zBranchtypetaken = zhint;/d' -e 's/zBranchtypetaken = zBranchType_UNKNOWN/zBranchTaken = zBranchType_UNKNOWN/' \
    model.c >older.c
target old older.c | jq -r .reset | grep -Fqx BranchTaken
count=$((count+2))
reject 'unaccounted reader or writer' target new selected tokens older.c
target new model.c >/dev/null
reject 'unaccounted reader or writer' target old selected tokens model.c
{ cat model.c; echo '// Branchtypetaken'; } >edited.c
reject 'unaccounted reader or writer' target new selected tokens edited.c
sed 's/zgaz37/zgaz38/' model.c >edited.c
reject 'unaccounted reader or writer' target new selected tokens edited.c
sed '/zBranchTaken = zBranchType_UNKNOWN/d' older.c >edited.c
"$bin" select manifest.json edited.c >selected
reject 'wrong reset target' target old selected tokens edited.c
sed 's/zHaveBRBExt(unit/zHaveBRBExt(int/' model.c >edited.c
reject 'changed formal type HaveBRBExt' select manifest.json edited.c
sed 's/INT64_C(55)/zcbz3776/' model.c >edited.c
reject 'formal collision' select manifest.json edited.c
sed 's/lbits ztarget/lbits zother/' model.c >edited.c
reject 'unexpected signature BranchTo' select manifest.json edited.c

# The rows of a small program do not have the declarations of the model.
echo '[["BranchTo",["target"],[["declare","zcbz31","unit"],["jump",2]]],["Hint_Branch",[],[]]]' >rows
digest=$(printf '[["BranchTo",["declare","zcbz31","unit"]]]\n' | shasum -a 256 | cut -d' ' -f1)
reject "changed local declarations 1 $digest" locals rows

# Sail writes a doubled z for a z inside a name.
printf 'unit za(unit x)\n{\n  return x;\n}\n\nunit zbzzc(unit x)\n{\n  return x;\n}\n' >older
sed 's/return x/return  x/' older >newer
echo '{"decoder":{"3":"a"},"execution":{"8":"bzc"},"sail_sha256":{"a":"s1","bzc":"s2"}}' >reached
a=3fca69f84f197a74a6b8e0078803d5a0490d731738fcd441d39e905dbb8a736f
b=25d91a1119b0dfc789d40cc06f185775571e092c69422e8f59c8ef4262cbede0
echo "{\"decoder\":{\"3\":[\"s1\",\"$a\"]},\"execution\":{\"8\":[\"s2\",\"$b\"]}}" >saved
accept "{\"decoder\":{\"3\":[\"za\",\"s1\",\"$a\",\"f25d90bbb298014d4e83660e752e887bd032beddbe907469978c5ad00edd841c\"]},\"execution\":{\"8\":[\"zbzzc\",\"s2\",\"$b\",\"5accb1fb046599594a21076c5049be4b7497261196d5ed88c59ddeed78a6c1e2\"]}}" \
    definitions reached older newer saved
reject 'wrong old body za' definitions reached newer newer saved
sed 's/"s2"/"s3"/' saved >edited
reject 'wrong old body zbzzc' definitions reached older newer edited
sed 's/"s2",/"s2","s2",/' saved >edited
reject 'wrong old body zbzzc' definitions reached older newer edited

# verify EDIT writes both documents after one change.
documents() {
    jq -ncS -f record.jq | jq -cS "$1" >both
    jq -cS '.[0]' both >record
    jq -cS '.[1]' both >inventory
}
documents .
accept "$(jq -cS .totals inventory)" verify record inventory
while IFS='|' read -r reason edit; do
    documents "$edit"
    reject "$reason" verify record inventory
done <<'EDITS'
different selected C functions|.[0].groups.system += ["zextra"]
duplicate or missing selection|.[0].groups.system[2] = "zsystem1"
duplicate or missing selection|del(.[0].definitions.zsystem1)
different model size|.[1].old += 1
different model size|.[1].removed += ["zalso"]
unaccounted comparison result|.[1].definitions.zother3 = "renamed"
unaccounted comparison result|.[1].totals.identical += 1
different selected inventory|.[0].definitions.zsystem1 = "other"
different inventory totals|.[0].compared.system = {}
different Arm inputs|.[0].before = .[0].after
incomplete body bindings|.[0].bindings.decoder["7"][0] = "zdecoder8"
different location map|.[0].recording.locations["40"] = 24
different location map|.[0].recording.binding.archive = "another"
unverified recording or arithmetic helper|.[0].profiles[1] = "0"
unverified recording or arithmetic helper|del(.[0].recording.binding.definitions.zIsZero)
mismatched profiles|.[0].prior.hint = true
mismatched profiles|.[0].generated.reset = false
different context effects|.[0].context.controls += [12]
different context effects|.[0].context.bodies.Other = ""
invalid compiler observations|del(.[0].registers)
different wrapper observations|.[0].address.output = [3]
different wrapper observations|.[0].address = {current: [1], output: [1], earlier: [1], snapshot: [1]}
EDITS
echo "Checked $count branch projection cases."
finished=yes
