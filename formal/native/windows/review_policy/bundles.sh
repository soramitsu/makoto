#!/bin/sh
# Called by test.sh from its private directory with fresh test credentials.
# Generate the fixture independently, including the toolchain, lock,
# witness bytes and domain-separated pins.
set -eu
bin=$1 ssl=$2 signer=$3
work=$PWD
digest() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | shasum -a 256 | cut -d' ' -f1; }
hex() { od -An -v -tx1 "$1" | tr -d ' \n'; }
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
verdict() {
    ofuda=$(digest ofuda "$name.ofuda")
    jq -cn --arg p "$ofuda" --arg a "$artifact" '
        {kind:"verify",outcome:"accepted",reviewed:true,schema:"makoto.kamotsu.message.v0",
         ofuda:("sha256:"+$p),artifact:("sha256:"+$a)}' >verify.json
}
fixture() {
    name=$1 count=$2 version=$3
    mkdir "$4"
    cd "$4"
    mkdir reviews "$name.evidence"
    printf 'synthetic image' >"$name.exe"
    artifact=$(digest artifact "$name.exe")
    jq -cn --arg n "$name" '
        {schema:"makoto.specification-review.v1",kind:"bin",package:$n,language:"0.2.0",edition:"0.1",
         interfaces:[{module:"main",digest:"interface"}],policy:"policy",grants:["io"],dependencies:[]}' >subject.json
    "$ssl" pkeyutl -rawin -sign -inkey "$work/a.key" -in subject.json -out "reviews/$signer.sig"
    "$ssl" pkeyutl -rawin -verify -inkey "$work/$signer.pem" -pubin \
        -sigfile "reviews/$signer.sig" -in subject.json >/dev/null
    # The compiler writes the kernel as a table and the rules as an integer.
    printf '%s\n' 'lock = 1' '[toolchain]' 'makoto = "0.1.0"' 'build = "build-id"' \
        'prelude = "prelude-id"' 'proof_library = "library-id"' \
        'portfolio = "test"' 'ukehi_rules = 2' 'saniwa_profile = "makoto-linear/3"' \
        '[toolchain.kernel]' 'name = "makoto-linear"' 'version = "3"' 'build = "kernel-id"' >Kamotsu.lock
    mkdir framed
    i=0
    while [ "$i" -lt "$count" ]; do
        printf 'makoto.evidence.v1\000proof %s' "$i" >"framed/$i"
        printf '[[obligation]]\nid = "id-%s"\ngoal = "goal-%s"\nproof = "portfolio/test"\n' \
            "$i" "$i" >>Kamotsu.lock
        i=$((i+1))
    done
    shasum -a 256 framed/* >pins
    while read -r id file; do
        printf 'proof %s' "${file#framed/}" >"$name.evidence/$id"
    done <pins
    jq -Rn '[inputs | split("  ") | (.[1]|split("/")|last) as $i |
        {id:("id-"+$i),goal:("goal-"+$i),status:"proved",axioms:[],evidence:("sha256:"+.[0])}]' <pins >goals
    provider=''
    if [ "$version" = 3 ]; then
        printf 'provider bytes' >provider.lock
        provider=$(digest tool provider.lock)
    fi
    jq -cn --slurpfile r subject.json --slurpfile g goals --arg n "$name" --arg v "$version" \
        --argjson count "$count" --arg a "$artifact" --arg p "$provider" '
        {package:{name:$n,kind:"bin"},stage:"S0",entry_points:["main::main"],
         artifact:{digest:("sha256:"+$a),size:15},edition:$r[0].edition,
         interfaces:$r[0].interfaces,capabilities:{granted:$r[0].grants},
         package_policy:{verdict:"pass",digest:$r[0].policy},assumptions:[],
         toolchain:{makoto:"0.2.0",build:"build-id",prelude:"prelude-id",
                    proof_library:"library-id",portfolio:"test",ukehi_rules:2,saniwa_profile:"makoto-linear/3",
                    kernel:{build:"kernel-id",name:"makoto-linear",version:"3"}},
         codegen:{recipe:{id:("cc-windows-arm64/"+$v)},reproducible:true,
                  evidence_kind:"trusted-native-rebuild",target:"aarch64-pc-windows-msvc"},
         obligations:$g[0],summary:{total:$count,proved:$count,assumed:0,open:0}}
         + if $p=="" then {} else {runtime:{components:[{id:"windows-static-crypto/1",digest:("sha256:"+$p)}]}} end' >"$name.ofuda"
    verdict
    printf '%s\n' "$name.exe" "$name.ofuda" verify.json Kamotsu.lock subject.json \
        "reviews/$signer.sig" "$name.evidence/"* >names
    if [ "$version" = 3 ]; then echo provider.lock >>names; fi
    jq -Rsc 'split("\n")[:-1]' names >members
    jq -cn --slurpfile files members --arg n "$name" --arg k "$signer" \
        --arg d "$(digest review subject.json)" --arg s "$(hex "reviews/$signer.sig")" '
        {arch:"aarch64",name:$n,files:$files[0],fixture:{reviewer:$k,
         approvals:{($n):{digest:$d,signature:$s}}}}' >request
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
for edit in 's/lock = 1/lock = true/' 's/0.1.0/0.2.0/' 's/build-id/other/' 's/id-0/id-1/' \
        's/goal-1/other/' 's@portfolio/test@portfolio/other@'; do
    sed "$edit" baseline >Kamotsu.lock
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
kernel version as integer|{sub(/^version = "3"/,"version = 3"); print}
kernel version as array|{sub(/^version = "3"/,"version = [\"3\"]"); print}
kernel version as table|{sub(/^version = "3"/,"version = {}"); print}
prelude as integer|{sub(/^prelude = .*/,"prelude = 2"); print}
prelude as table|{sub(/^prelude = .*/,"prelude = {name = \"prelude-id\"}"); print}
rules as text|{sub(/^ukehi_rules = 2/,"ukehi_rules = \"2\""); print}
rules as decimal|{sub(/^ukehi_rules = 2/,"ukehi_rules = 2.0"); print}
rules as boolean|{sub(/^ukehi_rules = 2/,"ukehi_rules = true"); print}
changed kernel name|{sub(/^name = "makoto-linear"/,"name = \"other\""); print}
changed kernel version|{sub(/^version = "3"/,"version = \"4\""); print}
changed kernel build|{sub(/kernel-id/,"other"); print}
changed prelude|{sub(/prelude-id/,"other"); print}
changed proof library|{sub(/library-id/,"other"); print}
changed profile|{sub(/makoto-linear\/3/,"makoto-linear/4"); print}
changed rules|{sub(/^ukehi_rules = 2/,"ukehi_rules = 3"); print}
negative rules|{sub(/^ukehi_rules = 2/,"ukehi_rules = -2"); print}
LOCKS
mv baseline Kamotsu.lock
cp crypto.ofuda certificate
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
kernel version as integer|.toolchain.kernel.version=3
build as table|.toolchain.build={}
rules as text|.toolchain.ukehi_rules="2"
rules as boolean|.toolchain.ukehi_rules=true
rules as array|.toolchain.ukehi_rules=[2]
changed kernel build|.toolchain.kernel.build="other"
changed kernel version|.toolchain.kernel.version="4"
changed rules|.toolchain.ukehi_rules=3
OFUDA
for edit in 's/"version":"3"/&,"version":"3"/' 's/"ukehi_rules":2/&,"ukehi_rules":2/'; do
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
