#!/bin/sh
# Called by test.sh from its private directory with fresh test credentials.
set -eu
bin=$1 ssl=$2 signer=$3
work=$PWD
# shellcheck source=release.sh
. "$(dirname "$0")/release.sh"
reject() {
    status=0
    "$bin" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "expected refusal for $*" >&2
        exit 1
    fi
}
# Pass the same ordered name and member-byte interface as the ZIP adapter.
bundle() {
    jq -r '.files[]' "$2" >files
    request=$2
    action=$1
    set -- bundle "$request"
    while IFS= read -r member_path; do set -- "$@" "$member_path"; done <files
    if [ "$action" = accept ]; then
        "$bin" "$@" >measured
        test "$(cat measured)" = "$count"
    else
        reject "$@"
        grep -Fq "$action" error
    fi
}

fixture gate 8 2 gate
bundle accept request
jq -c '.files+=["gate.exe"]' request >bad
bundle duplicated bad
cd "$work"
fixture octet 11 1 octet
bundle accept request
cd "$work"
fixture tls 113 3 earlier
bundle 'proof coverage' request
cd "$work"
fixture tls 119 3 tls
bundle accept request
cd "$work"
fixture crypto 43 3 crypto
bundle accept request
jq -c '.arch="x86_64"' request >bad
bundle 'unexpected release' bad
jq -c '.files+=["../extra"]' request >bad
bundle duplicated bad
for file in crypto.exe crypto.ofuda provider.lock subject.json "reviews/$signer.sig" crypto.evidence/*; do
    cp "$file" saved
    printf ' ' >>"$file"
    bundle 'invalid Windows review' request
    mv saved "$file"
done
cp verify.json original
for edit in '.reviewed=false' '.reviewed=1' '.outcome="refused"' '.kind="release"' '.schema="old"'; do
    jq -c "$edit" original >verify.json
    bundle 'verification record' request
done
mv original verify.json

cp Kamotsu.lock baseline
for edit in 's/lock = 1/lock = true/' 's/makoto = "0\.1\.0"/makoto = "0.2.0"/' 's/build-id/other/' 's/id-0/id-1/' \
        's/goal-1/other/' 's@portfolio/linear-elimination@portfolio/other@' \
        's/name = "makoto-linear"/name = "other"/' 's/version = "4"/version = "3"/' \
        's/version = "4"/version = 4/' 's/kernel-id/other/' '/kernel-id/d' \
        's/ukehi_rules = 2/ukehi_rules = 1/' 's/ukehi_rules = 2/ukehi_rules = "2"/' \
        's/ukehi_rules = 2/ukehi_rules = 2.0/'; do
    sed "$edit" baseline >Kamotsu.lock
    bundle locked request
done
for extra in toolchain.extra toolchain.kernel.extra; do
    { cat baseline; printf '[%s]\nextra = 1\n' "$extra"; } >Kamotsu.lock
    bundle locked request
done
# The toolchain table must hold exactly the fields of the Ofuda. Each row
# makes one change to the lock with an awk program.
while IFS='|' read -r change program; do
    awk "$program" baseline >Kamotsu.lock
    if cmp -s baseline Kamotsu.lock; then echo "unchanged lock for $change" >&2; exit 1; fi
    (bundle locked request) || { echo "expected a refused lock for $change" >&2; exit 1; }
done <<'LOCKS'
extra kernel key|{print} /^version = /{print "extra = \"x\""}
extra toolchain key|{print} /^prelude = /{print "extra = \"x\""}
missing kernel name|!/^name = /
missing kernel version|!/^version = /
missing kernel build|!/^build = "kernel-id"/
missing kernel table|/^\[toolchain.kernel\]/{skip=4} skip-- <= 0
missing prelude|!/^prelude = /
missing rules|!/^ukehi_rules = /
renamed kernel key|{sub(/^name = /,"label = "); print}
renamed toolchain key|{sub(/^prelude = /,"other = "); print}
repeated kernel key|{print} /^version = /
repeated kernel table|{print} /^build = "kernel-id"/{print "[toolchain.kernel]"}
repeated prelude|{print} /^prelude = /
repeated rules|{print} /^ukehi_rules = /
kernel as text|/^\[toolchain.kernel\]/{print "kernel = \"kernel-id\""; skip=4} skip-- <= 0
kernel version as integer|{sub(/^version = "4"/,"version = 4"); print}
kernel version as array|{sub(/^version = "4"/,"version = [\"4\"]"); print}
kernel version as table|{sub(/^version = "4"/,"version = {}"); print}
prelude as integer|{sub(/^prelude = .*/,"prelude = 2"); print}
prelude as table|{sub(/^prelude = .*/,"prelude = {name = \"prelude-id\"}"); print}
rules as text|{sub(/^ukehi_rules = 2/,"ukehi_rules = \"2\""); print}
rules as decimal|{sub(/^ukehi_rules = 2/,"ukehi_rules = 2.0"); print}
rules as boolean|{sub(/^ukehi_rules = 2/,"ukehi_rules = true"); print}
changed kernel name|{sub(/^name = "makoto-linear"/,"name = \"other\""); print}
changed kernel version|{sub(/^version = "4"/,"version = \"3\""); print}
changed kernel build|{sub(/kernel-id/,"other"); print}
changed prelude|{sub(/prelude-id/,"other"); print}
changed proof library|{sub(/library-id/,"other"); print}
changed profile|{sub(/makoto-linear\/4/,"makoto-linear/3"); print}
changed rules|{sub(/^ukehi_rules = 2/,"ukehi_rules = 3"); print}
negative rules|{sub(/^ukehi_rules = 2/,"ukehi_rules = -2"); print}
LOCKS
cp crypto.ofuda certificate
# Matching unsupported versions or types are still invalid.
for rules in 3 '"2"'; do
    sed "s/ukehi_rules = 2/ukehi_rules = $rules/" baseline >Kamotsu.lock
    jq -c --argjson rules "$rules" '.toolchain.ukehi_rules=$rules' certificate >crypto.ofuda
    verdict
    bundle locked request
done
sed -e 's/^\[toolchain\.kernel\]$/kernel = "kernel-id"/' -e '/^name = /d' \
    -e '/^version = /d' -e '/^build = "kernel-id"/d' baseline >Kamotsu.lock
jq -c '.toolchain.kernel="kernel-id"' certificate >crypto.ofuda
verdict
bundle locked request
mv baseline Kamotsu.lock
# Rebind the verification record to each edited document before comparing it to the lock.
for edit in '.toolchain.kernel.name="other"' '.toolchain.kernel.version="3"' \
        '.toolchain.kernel.build="other"' '.toolchain.kernel.version=4' \
        '.toolchain.kernel="kernel-id"' '.toolchain.kernel.extra=1' 'del(.toolchain.kernel.build)' \
        '.toolchain.ukehi_rules=1' '.toolchain.ukehi_rules="2"' '.toolchain.ukehi_rules=true'; do
    jq -c "$edit" certificate >crypto.ofuda
    verdict
    bundle locked request
done
sed 's/"ukehi_rules":2/"ukehi_rules":2.0/' certificate >crypto.ofuda
verdict
bundle locked request
for edit in '.assumptions=["unchecked"]' '.entry_points=["main::other"]' '.interfaces=[]' \
        '.edition="other"' '.capabilities.granted=["env"]' '.toolchain.makoto="0.1.0"' \
        '.package_policy.digest="other"' '.codegen.evidence_kind="other"' '.summary.assumed=false' \
        '.obligations[-1].status="open"' '.obligations[-1].axioms=["unknown"]' \
        'del(.obligations[-1])|.summary.total=42|.summary.proved=42'; do
    jq -c "$edit" certificate >crypto.ofuda
    verdict
    bundle 'invalid Windows review' request
done
# The same changes in the Ofuda leave it without a matching lock.
while IFS='|' read -r change program; do
    jq -c "$program" certificate >crypto.ofuda
    if cmp -s certificate crypto.ofuda; then echo "unchanged Ofuda for $change" >&2; exit 1; fi
    verdict
    (bundle locked request) || { echo "expected a refused Ofuda for $change" >&2; exit 1; }
done <<'OFUDA'
extra kernel key|.toolchain.kernel.extra="x"
missing kernel key|del(.toolchain.kernel.name)
missing kernel table|del(.toolchain.kernel)
missing rules|del(.toolchain.ukehi_rules)
empty kernel table|.toolchain.kernel={}
kernel as text|.toolchain.kernel="kernel-id"
kernel version as integer|.toolchain.kernel.version=4
build as table|.toolchain.build={}
rules as text|.toolchain.ukehi_rules="2"
rules as boolean|.toolchain.ukehi_rules=true
rules as array|.toolchain.ukehi_rules=[2]
changed kernel build|.toolchain.kernel.build="other"
changed kernel version|.toolchain.kernel.version="3"
changed rules|.toolchain.ukehi_rules=3
OFUDA
for edit in 's/"version":"4"/&,"version":"4"/' 's/"ukehi_rules":2/&,"ukehi_rules":2/'; do
    sed "$edit" certificate >crypto.ofuda
    verdict
    if cmp -s certificate crypto.ofuda; then exit 1; fi
    bundle 'invalid Windows review' request
done
sed 's/"size":15/"size":15.0/' certificate >crypto.ofuda
verdict
bundle 'verification record' request
mv certificate crypto.ofuda
verdict

# A matching signature in both the archive and fixture is insufficient.
# The independent verifier must reject a signature on different bytes.
cp subject.json changed
printf ' ' >>changed
"$ssl" pkeyutl -rawin -sign -inkey "$work/a.key" -in changed -out "reviews/$signer.sig"
jq -c --arg sig "$(hex "reviews/$signer.sig")" '.fixture.approvals.crypto.signature=$sig' request >bad
bundle accept bad
if "$ssl" pkeyutl -rawin -verify -inkey "$work/$signer.pem" -pubin \
        -sigfile "reviews/$signer.sig" -in subject.json >/dev/null 2>&1; then exit 1; fi

cd "$work"
mkdir provider reviewed
echo '{"group":"provider","operator":true,"signed":true}' >group
reject inventory group provider
touch provider/tls.zip provider/crypto.zip provider/provenance.json provider/operator.json provider/tls-trace.json
test "$("$bin" inventory group provider)" = '["crypto","tls"]'
jq '.signed=false' group >bad
reject inventory bad provider
grep -Fq attested error
jq '.operator=false' group >bad
reject inventory bad provider
rm provider/operator.json
reject inventory group provider
echo '{"group":"reviewed","operator":false,"signed":false}' >group
reject inventory group reviewed
for n in codec divrem echo files fill gate ledger mask octet pair search transfer workspace; do touch "reviewed/$n.zip"; done
"$bin" inventory group reviewed >names
jq -e 'length==13 and index("crypto")==null and index("tls")==null' names >/dev/null
jq -c '{tls:.,crypto:(.+{subject:"different"})}' plan >marker
"$bin" marker marker marker >ok
for edit in 'del(.crypto)' '.tls=.crypto' '.tls.policy_sha256="other"'; do
    jq -c "$edit" marker >bad
    reject marker bad marker
done
sed 's/"required":2/"required":2.0/g' marker >bad
reject marker bad marker
echo 'Checked fixture archives for four packages, rejected the earlier TLS count and verified witness and lock bindings.'
