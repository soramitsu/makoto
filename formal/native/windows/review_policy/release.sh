# Generate one complete synthetic release independently of the checkers,
# including the toolchain, lock, witness bytes and domain-separated pins.
# bundles.sh and the host test load this file. They set `work` to the
# directory with the key files, `ssl` to OpenSSL 3 and `signer` to the
# public key in hexadecimal.
# shellcheck shell=sh disable=SC2154
digest() { { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | shasum -a 256 | cut -d' ' -f1; }
hex() { od -An -v -tx1 "$1" | tr -d ' \n'; }
verdict() {
    ofuda=$(digest ofuda "$name.ofuda")
    jq -cn --arg p "$ofuda" --arg a "$artifact" '
        {kind:"verify",outcome:"accepted",reviewed:true,schema:"makoto.kamotsu.message.v0",
         ofuda:("sha256:"+$p),artifact:("sha256:"+$a)}' >verify.json
}
# fixture NAME COUNT RECIPE DIRECTORY enters the new DIRECTORY. The file
# `names` lists the archive members in order and `request` holds the
# question for the checker with the matching signature file.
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
    # Lock format 1 pins the compiler separately from the source language.
    # Exercise both released rule numbers and the nested kernel identity.
    if [ "$version" = 1 ]; then
        rules=1 profile=3
    else
        rules=2 profile=4
    fi
    printf '%s\n' 'lock = 1' '[toolchain]' 'makoto = "0.1.0"' 'build = "build-id"' \
        'prelude = "prelude-id"' 'proof_library = "library-id"' \
        "portfolio = \"linear-elimination/$profile\"" "ukehi_rules = $rules" \
        "saniwa_profile = \"makoto-linear/$profile\"" '[toolchain.kernel]' \
        'name = "makoto-linear"' "version = \"$profile\"" 'build = "kernel-id"' >Kamotsu.lock
    mkdir framed
    i=0
    while [ "$i" -lt "$count" ]; do
        printf 'makoto.evidence.v1\000proof %s' "$i" >"framed/$i"
        printf '[[obligation]]\nid = "id-%s"\ngoal = "goal-%s"\nproof = "portfolio/linear-elimination/%s"\n' \
            "$i" "$i" "$profile" >>Kamotsu.lock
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
        --argjson rules "$rules" --arg profile "$profile" \
        --argjson count "$count" --arg a "$artifact" --arg p "$provider" '
        {package:{name:$n,kind:"bin"},stage:"S0",entry_points:["main::main"],
         artifact:{digest:("sha256:"+$a),size:15},edition:$r[0].edition,
         interfaces:$r[0].interfaces,capabilities:{granted:$r[0].grants},
         package_policy:{verdict:"pass",digest:$r[0].policy},assumptions:[],
         toolchain:{makoto:"0.2.0",build:"build-id",prelude:"prelude-id",proof_library:"library-id",
                    kernel:{name:"makoto-linear",version:$profile,build:"kernel-id"},
                    portfolio:("linear-elimination/"+$profile),ukehi_rules:$rules,
                    saniwa_profile:("makoto-linear/"+$profile)},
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
