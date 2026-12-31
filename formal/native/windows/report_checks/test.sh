#!/bin/sh
# Check archived witness recovery independently of the Lean module generators.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    checker=$tmp/report_checks
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$checker" >&2
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
refuse() {
    status=0
    "$checker" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || ! grep -q 'invalid Windows proof report' error; then
        echo "expected refusal for $*" >&2
        exit 1
    fi
}
sha() { shasum -a 256 "$1" | cut -d ' ' -f1; }
printf 'MZ\000\377\000' >binary
{ printf 'makoto.artifact.v1\000'; cat binary; } >framed
for arch in aarch64 x86_64; do
    arm=false
    wrong=true
    if [ "$arch" = aarch64 ]; then arm=true; wrong=false; fi
    printf '{"mode":"program","arch":"%s","artifact":"sha256:%s"}\n' "$arch" "$(sha framed)" >request
    printf 'import PE\r\ndef program := loadPE %s 5 0x00ff005a4d\r\n' "$arm" >good
    "$checker" request good >observed
    cmp binary observed
    for change in "s/$arm/$wrong/" 's/ 5 / 05 /' 's/ 5 / 4 /' 's/00ff/ff/' 's/ff/fF/' \
                  's/ff/fe/' 's/5a4d/5a4/' 's/def program/def prog/'; do
        sed "$change" good >bad
        refuse request bad
    done
    cat good good >bad
    refuse request bad
done
echo '{"mode":"frames","size":2}' >request
printf 'def frame0 := first\ndef frame1 := last\ndef frames := lookup\n' >data
"$checker" request data >observed
test "$(cat observed)" = '["first","last"]'
for edit in 's/frame0/frame1/' 's/frame1/frame01/' 's/last//' '/frame0/d'; do
    sed "$edit" data >bad
    refuse request bad
done
echo '{"mode":"responses","size":38,"start":36,"width":36}' >request
echo 'theorem a (rows := [[0, 37, 37]]) and b (rows := [[]])' >part
"$checker" request part >observed
test "$(cat observed)" = '[[0,37,37],[]]'
for change in 's/37/38/' 's/37/-1/' 's/37/true/' 's/37/2.0/' 's/37/1e2/' 's/37/18446744073709551616/' \
              's/37/null/' 's/37/[]/' 's/ and b.*//' 's/ and b/ (rows := [[]]) and b/'; do
    sed "$change" part >bad
    refuse request bad
done

# Hash the original JSON bytes, preserving CRLF, whitespace and file order.
echo '{"mode":"archive"}' >request
mkdir archive
printf 'leanprover/lean4:v4.30.0\n' >pin
cp pin archive/lean-toolchain
printf 'import Foo\r\n' >archive/Part.lean
: >archive/Foo.lean
printf ' { "source_sha256": {"Part.lean":"%s", "Foo.lean":"%s"} }\r\n' \
    "$(sha archive/Part.lean)" "$(sha archive/Foo.lean)" >results
cp results archive/results.json
{ sha results; cat results; } >expected
"$checker" request pin archive >observed
cmp expected observed
cp pin archive/Extra.lean
refuse request pin archive
rm archive/Extra.lean
echo changed >>archive/Part.lean
refuse request pin archive
printf 'import Foo\r\n' >archive/Part.lean
mv archive/Foo.lean saved
refuse request pin archive
ln -s ../saved archive/Foo.lean
refuse request pin archive
rm archive/Foo.lean
mv saved archive/Foo.lean
sed 's/{ "/{ "other":1, "other":2, "/' results >archive/results.json
refuse request pin archive
grep -q 'duplicate key' error
cp results archive/results.json
echo changed >archive/lean-toolchain
refuse request pin archive
grep -q toolchain error
echo 'Checked Windows Lean inventories, PE literals, frame ordering and response bounds.'

# This expected inventory is independent of the module planner. The
# scheduled cases use a full part plus the first frame of the next one.
mkdir model
echo "import Lean" >model/Windows.lean
echo "import Lean" >CoreJson.lean
for kind in entries writes diagnostics; do
    jq -c --arg kind "$kind" --arg pin "$(sha CoreJson.lean)" '
        {mode:"modules",kind:$kind,shared:["Windows","CoreJson"],
         targets:(if $kind=="entries" then ["pair","octet","workspace","transfer","search","divrem","mask","codec","fill","ledger"]
                  elif $kind=="writes" then ["mask","codec","ledger","fill","search","divrem","transfer"]
                  else ["octet","pair","workspace"] end),
         cases:(if $kind=="writes" then
                  {mask:37,codec:37,ledger:37,fill:37,search:37,divrem:37,transfer:37}
                elif $kind=="diagnostics" then
                  {octet_read:37,workspace_alloc:37,pair_first_read:37,pair_second_read:37,pair_first_alloc:37,pair_second_alloc:37}
                else {} end),part:36,block:8,
         hashes:(reduce (.[$kind].generated[], "Windows","CoreJson") as $name
                     ({}; .[$name+".lean"]=$pin))}' "$here/module-names.json" >modules
    "$checker" modules model CoreJson.lean >verdict
    test "$(cat verdict)" = ok
    for change in '.hashes["Windows.lean"]="bad"' '.hashes["Extra.lean"]="extra"' \
                  'del(.hashes["CoreJson.lean"])' '.shared[0]="../Windows"'; do
        jq -c "$change" modules >bad
        refuse bad model CoreJson.lean
    done
    if [ "$kind" = entries ]; then
        jq -c 'del(.hashes["Bytes248.lean"])' modules >bad
    else
        jq -c '.cases |= with_entries(.value=36)' modules >bad
        sed 's/:37/:9999999999999999999999999999999/g' modules >huge
        refuse huge model CoreJson.lean
        grep -q Part error
    fi
    refuse bad model CoreJson.lean
done
echo 'Checked independent entry, write and diagnostic module inventories.'
