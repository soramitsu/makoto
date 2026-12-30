#!/bin/sh
# Generate the manifests, evidence identities and two ZIP encodings
# independently of the Makoto implementation.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    pkg=$work/formal/native/s1_contracts
    lib=$work/libraries/flate2
    mkdir -p "$pkg" "$lib"
    cp -R "$here/src" "$here/Kamotsu.toml" "$pkg/"
    src=$here/../../../libraries/flate2
    cp -R "$src/src" "$src/Kamotsu.toml" "$lib/"
    "${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
    bin=$pkg/target/debug/s1_contracts
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}
mkdir transfer.evidence empty
cat >core <<'JSON'
{"spec_fns":[],"lemmas":[],"fns":[{"name":{"module":"main","name":"unused"}},
{"name":{"module":"main","name":"run"}}],"examples":[{"name":{"module":"main","name":"case"}}]}
JSON
cat >packet <<'JSON'
{"base":"base","codegen":{"target":"x64"},"toolchain":{"build":"build"},"obligations":[]}
JSON
for i in 0 1 2; do
    owner=run
    kind=postcondition
    if [ "$i" = 1 ]; then owner=case; kind=example; fi
    id="main::$owner#$i"
    printf '{"base":"base", "goal":"goal-%s", "id":"%s"}\n' "$i" "$id" >"$i.data"
    key=$({ printf 'makoto.evidence.v1\0'; cat "$i.data"; } | shasum -a 256 | cut -d' ' -f1)
    cp "$i.data" "transfer.evidence/$key"
    jq --arg id "$id" --arg goal "goal-$i" --arg cls "$kind" --arg hash "sha256:$key" \
        '.obligations += [{id:$id,goal:$goal,class:$cls,status:"proved",axioms:[],evidence:$hash}]' \
        packet >next
    mv next packet
done
zip -Xq -0 stored.zip transfer.evidence/*
zip -Xq packed.zip transfer.evidence/*
printf '0\n2\n' >counts
for arc in stored packed; do
    member=$(jq -r '.obligations[2].evidence | ltrimstr("sha256:")' packet)
    "$bin" member "$arc.zip" "transfer.evidence/$member" >extracted
    cmp 2.data extracted
    reject member "$arc.zip" gate.ofuda
    reject member "$arc.zip" "transfer.evidence/$member" extra
    mkdir "$arc"
    "$bin" stage transfer core packet "$arc.zip" "$arc" >tag
    test "$(cat tag)" = '["x64","build"]'
    cmp core "$arc/core.json"
    cmp counts "$arc/counts"
    cmp 0.data "$arc/1.0.cert"
    cmp 2.data "$arc/1.1.cert"
    "$bin" verify transfer core packet "$arc.zip" "$arc" >verified
    cmp tag verified
    reject stage transfer core packet "$arc.zip" "$arc"
    for f in core.json counts 1.0.cert 1.1.cert; do
        cp "$arc/$f" saved
        printf x >>"$arc/$f"
        reject verify transfer core packet "$arc.zip" "$arc"
        mv saved "$arc/$f"
    done
done
# Keep the full public order for the receipt audit, including examples.
digest=$({ printf 'makoto.core.v1\0'; cat core; } | shasum -a 256 | cut -d' ' -f1)
jq --arg hash "sha256:$digest" '
    .package.name="transfer" | .core=$hash | .definitions="definitions" |
    .toolchain.prelude="prelude" | .toolchain.ukehi_rules=1 |
    .obligations |= map(.depends_on=[])
' packet >transfer.ofuda
jq '{name:.package.name,core,definitions,prelude:.toolchain.prelude,
    rules:.toolchain.ukehi_rules,goals:[.obligations[]|{id,class,goal}]}' transfer.ofuda >observer
zip -Xq all.zip transfer.ofuda transfer.evidence/*
mkdir ordered
"$bin" stage-ordered transfer core observer all.zip ordered >tag
test "$(cat tag)" = '["x64","build"]'
cmp ordered/ofuda transfer.ofuda
for i in 0 1 2; do cmp "$i.data" "ordered/$i.cert"; done
"$bin" verify-ordered transfer core observer all.zip ordered >verified
cmp tag verified
reject stage-ordered transfer core observer all.zip ordered
for change in '.name="ledger"' '.core="changed"' '.definitions="other"' '.prelude="other"' '.rules=2' \
              '.goals|=reverse' '.goals[0].class="example"' '.goals[1].goal="changed"' \
              '.goals[1].id="other"' 'del(.goals[1])'; do
    jq "$change" observer >bad
    reject stage-ordered transfer core bad all.zip empty
    test -z "$(ls -A empty)"
done
cp core extra
printf x >>extra
reject stage-ordered transfer extra observer all.zip empty
reject stage-ordered gate core observer all.zip empty
for f in ofuda 0.cert 1.cert 2.cert; do
    cp "ordered/$f" saved
    printf ' ' >>"ordered/$f"
    reject verify-ordered transfer core observer all.zip ordered
    mv saved "ordered/$f"
done
touch ordered/extra
reject verify-ordered transfer core observer all.zip ordered
cp transfer.ofuda original
for change in '.obligations[1].depends_on=["extra"]' '.obligations[2].axioms=["extra"]' \
              '.obligations[0].status="open"' '.base="other"' '.obligations[1].goal="changed"' \
              '.obligations[0].evidence=.obligations[1].evidence'; do
    jq "$change" original >transfer.ofuda
    zip -Xq rejected.zip transfer.ofuda transfer.evidence/*
    reject stage-ordered transfer core observer rejected.zip empty
    test -z "$(ls -A empty)"
done
# The service identity reader uses the complete ordered inventory.
cp -R transfer.evidence gate.evidence
jq '.package={name:"gate",kind:"bin"}' packet >gate.ofuda
zip -Xq gate.zip gate.ofuda gate.evidence/*
mkdir receipts
"$bin" unpack gate gate.zip receipts >retrieved
cmp gate.ofuda retrieved
diff -r gate.evidence receipts
reject unpack gate gate.zip receipts
reject unpack files gate.zip empty
reject unpack gate stored.zip empty
for change in '.package.name="other"' '.obligations[0].evidence="sha256:../oops"' \
    '.obligations[1].evidence=.obligations[0].evidence'; do
    jq "$change" retrieved >gate.ofuda
    zip -Xq invalid.zip gate.ofuda gate.evidence/*
    reject unpack gate invalid.zip empty
    test -z "$(ls -A empty)"
done
cp retrieved gate.ofuda
printf ' ' >>"$(find gate.evidence -type f | head -1)"
zip -Xq corrupted.zip gate.ofuda gate.evidence/*
reject unpack gate corrupted.zip empty
test -z "$(ls -A empty)"
for change in '.base="other"' '.obligations[0].goal="other"' '.obligations[0].id="main::run#4"' \
              '.obligations[1].class="call"' '.obligations[1].status="open"' \
              '.obligations[2].axioms=["extra"]' '.obligations[2].id=.obligations[0].id' \
              '.obligations[0].evidence=.obligations[1].evidence'; do
    jq "$change" packet >bad
    reject stage transfer core bad stored.zip empty
done
for change in '.examples += [.fns[1]]' '.fns += [.fns[1]]' '.fns[1].name.name="other"'; do
    jq "$change" core >bad
    reject stage transfer bad packet packed.zip empty
done
head -c 50 stored.zip >short.zip
reject stage transfer core packet short.zip empty
# Change just the example receipt. The ZIP CRC remains valid.
key=$(jq -r '.obligations[1].evidence[7:]' packet)
printf ' ' >>"transfer.evidence/$key"
zip -Xq changed.zip transfer.evidence/*
reject stage transfer core packet changed.zip empty
test -z "$(ls -A empty)"
for field in lemmas spec_fns; do
    mkdir "$field"
    jq ".$field=[.fns[0]]" core >declared
    "$bin" stage transfer declared packet absent.zip "$field" >tag
    cmp declared "$field/core.json"
    test ! -e "$field/counts"
    "$bin" verify transfer declared packet absent.zip "$field" >tag
    touch "$field/counts"
    reject verify transfer declared packet absent.zip "$field"
done
mkdir gate
"$bin" stage gate core packet absent.zip gate >tag
test -f gate/counts && test ! -s gate/counts
printf '%s\n' mask divrem search transfer codec fill ledger octet pair workspace gate files echo crypto tls |
    jq -Rn '[inputs | [.,["x64","build"],1]]' >suite
"$bin" suite suite >report
grep -Fxq 'refused echo' report
grep -Fxq 'checked transfer 1' report
grep -Fxq 'Windows contracts: 14/15 programs, 14/15 bodies' report
for change in '.[1][1][0]="arm"' '.[1][1][1]="other"' '.[2]=.[1]' '.[2][0]="other"' 'del(.[2])'; do
    jq "$change" suite >bad
    reject suite bad
done
echo 'Checked Windows receipt ownership, order, exact staged bytes, ZIP integrity and release consistency.'
