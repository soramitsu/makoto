#!/bin/sh
# Check the Windows verifier's independent policy reader. The ephemeral
# signer and verifier are OpenSSL processes, separate from Kamotsu.
set -eu
umask 077
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0)
        bin=$tmp/review_policy
        sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
            "$here" "$bin" >&2 ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
ssl=${OPENSSL:-openssl}
if [ -z "${OPENSSL:-}" ] && [ "$(uname -s)" = Darwin ]; then
    for path in /opt/homebrew/opt/openssl@3/bin/openssl /usr/local/opt/openssl@3/bin/openssl; do
        if [ -x "$path" ]; then ssl=$path; break; fi
    done
fi
cd "$tmp"
reject() {
    status=0
    "$bin" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "expected refusal for $*" >&2
        exit 1
    fi
}
hex() { od -An -v -tx1 | tr -d ' \n'; }
fixture=$repo/scripts/windows-reviews
# The qualification fixture independently computes this digest from
# the same two manifests and the six original policy texts.
"$bin" scope "$fixture" >scope
test "$("$bin" delegation scope "$fixture")" = ok
cp scope wrong
printf '\n' >>wrong
reject delegation wrong "$fixture"
grep -Fq 'approved scope' error
mkdir records
cp -R "$fixture/policies" "$fixture/"*signatures.json records/
printf '\r\n' >>records/policies/echo.toml
reject delegation scope records
printf '{"x":1,"x":2}' >records/provider-signatures.json
reject scope records
jq -sc . "$fixture/signatures.json" "$fixture/provider-signatures.json" >blocked
printf '%s' '{"package":"echo"}' >subject
printf '%s ' '{"package":"echo"}' >other
pin=$({ printf 'makoto.review.v1\000'; cat subject; } | shasum -a 256 | cut -d' ' -f1)
for n in a b outsider; do
    "$ssl" genpkey -algorithm ED25519 -out "$n.key"
    "$ssl" pkey -in "$n.key" -pubout -outform DER -out "$n.der"
    public=$(tail -c 32 "$n.der" | hex)
    test "${#public}" = 64
    printf '%s' "$public" >"$n.id"
    "$ssl" pkey -in "$n.key" -pubout -out "$public.pem"
    "$ssl" pkeyutl -rawin -sign -inkey "$n.key" -in subject -out "$public.sig"
    sig=$(hex <"$public.sig")
    jq -cn --arg id "$public" --arg sig "$sig" '{($id):$sig}' >"$n.json"
done
a=$(cat a.id)
b=$(cat b.id)
jq -sc 'add' a.json b.json >pair
policy() {
    printf '[specification]\nreview_attestations = %s\nreviewers = ["ed25519:%s","ed25519:%s"]\n' "$1" "$2" "$3"
}
policy 2 "$a" "$b" >valid
"$bin" operator valid blocked >trust
jq -e --slurpfile signatures pair \
    '.required==2 and .reviewers==($signatures[0]|keys)' trust >/dev/null
for threshold in 0 -1 true 1.0 3; do
    policy "$threshold" "$a" "$b" >bad
    reject operator bad blocked
done
policy 2 "$a" "$a" >bad
reject operator bad blocked
policy 1 "$a" "${b%?}" >bad
reject operator bad blocked
policy 1 "$a" "${b%?}Z" >bad
reject operator bad blocked
echo 'specification = "none"' >bad
reject operator bad blocked
cat valid valid >bad
reject operator bad blocked
for i in 0 1; do
    key=$(jq -r ".[$i].reviewer" blocked)
    policy 1 "$a" "$key" >ci
    "$bin" fixture ci >trusted
    reject operator ci blocked
    grep -Fq 'fixture' error
    # An ordinary reader keeps only the last of two equal names, which
    # would hide the excluded key.
    sed "s/\"reviewer\":\"$key\"/&,\"reviewer\":\"$b\"/" blocked >repeated
    jq -c . repeated >hidden
    jq -e --argjson i "$i" --arg b "$b" '.[$i].reviewer==$b' hidden >/dev/null
    "$bin" operator ci hidden >trusted
    reject operator ci repeated
    if grep -Fq 'fixture' error; then exit 1; fi
done
for edit in 'map(.reviewer)' '.[:1]' '.+[.[0]]' 'del(.[0].reviewer)' '.[1].reviewer|=ascii_upcase' '{}'; do
    jq -c "$edit" blocked >bad
    reject operator valid bad
done
sed 's/"approvals":{/&"mask":{},/' blocked >bad
if cmp -s blocked bad; then exit 1; fi
reject operator valid bad
"$bin" fixture "$fixture/policies/gate.toml" >trusted
reject operator "$fixture/policies/gate.toml" blocked

# The signer list conveys no trust. A signature by an unrelated key
# neither satisfies the threshold nor appears among selected reviewers.
reject record valid blocked a.json subject
grep -Fq quorum error
jq -sc 'add' a.json outsider.json >partial-set
reject record valid blocked partial-set subject
jq -sc 'add' pair outsider.json >extra
"$bin" record valid blocked extra subject >plan
"$bin" fixture-record valid pair subject >fixture-plan
cmp plan fixture-plan
hash=$(shasum -a 256 valid | cut -d' ' -f1)
jq -e --arg hash "$hash" --arg pin "sha256:$pin" --slurpfile trust trust \
    '. == ($trust[0]+{policy_sha256:$hash,subject:$pin})' plan >/dev/null
jq -r '.reviewers[]' plan >verify
while read -r id; do
    "$ssl" pkeyutl -rawin -verify -inkey "$id.pem" -pubin -sigfile "$id.sig" -in subject >/dev/null
    if "$ssl" pkeyutl -rawin -verify -inkey "$id.pem" -pubin -sigfile "$id.sig" -in other >/dev/null 2>&1; then
        exit 1
    fi
done <verify
if "$ssl" pkeyutl -rawin -verify -inkey "$a.pem" -pubin -sigfile "$b.sig" -in subject >/dev/null 2>&1; then
    exit 1
fi

# Validate the complete transport before handing any files to a verifier.
jq -cn --rawfile text valid 'reduce ["console","crypto","echo","files","gate","tls"][] as $p
    ({}; .[$p]=($text+"# "+$p+"\n"))' >policies
jq -c --arg pin "$pin" '{($pin):.}' pair >signatures
"$bin" inputs policies blocked signatures >got
jq -e --slurpfile p policies --slurpfile s signatures '.==[$p[0],$s[0]]' got >/dev/null
for edit in 'del(.crypto)' '.["../extra"]=""' '.gate=null' '.echo=""'; do
    jq -c "$edit" policies >bad
    reject inputs bad blocked signatures
done
for edit in '{}' '{"../escape":{}}' '.[]={}' '.[]["../escape"]="00"' '.[][]=null' '.[][]="ff"' '.[][]|=ascii_upcase'; do
    jq -c "$edit" signatures >bad
    reject inputs policies blocked bad
done
for file in policies signatures; do
    text=$(cat "$file")
    printf '%s,%s' "${text%\}}" "${text#\{}" >bad
    if [ "$file" = policies ]; then reject inputs bad blocked signatures
    else reject inputs policies blocked bad; fi
done
echo 'Checked two independent signers, six policies, both fixture exclusions and malformed review transports.'

sh "$here/bundles.sh" "$bin" "$ssl" "$a"
