#!/bin/sh
# Exercise the byte interface independently of the Windows process host.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here/../$1" "$tmp/$1" >&2 || return 1
    printf '%s\n' "$tmp/$1"
}
case $# in
    0) bin=$(build projection) ;;
    1) case "$1" in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
generator=${PROJECTION_CASES:-$(build projection_cases)}
cd "$tmp"
refuse() {
    status=0
    "$bin" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "expected refusal for $*" >&2
        exit 1
    fi
}
mkdir core
# A one-function program with different source and writer literal tags.
# The identity was computed with an independent SHA-256 implementation.
printf '%s' "$(cat "$here/example.json")" >raw
digest=sha256:0b5dd99edd18cf4dd19f8bacf07dddecc5628089210f5d7feee95801565a33c6
readers='octet pair workspace'
writers='mask codec ledger fill search divrem transfer'
for name in $readers $writers; do cp raw "core/$name.json"; done
jq -cn --arg names "$readers $writers" --arg hash "$digest" \
    'reduce ($names|split(" ")[]) as $n ({}; .[$n]={core:$hash})' >entries
for model in reader writer; do
    if [ "$model" = reader ]; then
        names=$readers kind=Source tag=lit
    else
        names=$writers kind=Writer tag=num
    fi
    "$generator" "$here/../projection_cases/$model-cases.json" >cases
    if [ "$model" = reader ]; then required='10 accepted of 88 projections'
    else required='7 accepted of 63 projections'; fi
    "$bin" --controls "$model" cases >found
    printf '%s\n' "$required" >required
    cmp required found
    cat found
    jq -c '.[0][2]="different"' cases >bad
    refuse --controls "$model" bad
    jq -c '.[1:]' cases >bad
    refuse --controls "$model" bad
    "$bin" --plan "$model" >plan
    jq -e --arg names "$names" --arg m "$kind" '
      .names == ($names|split(" ")) and
      .common == ["CoreJson","CoreBytes","DecodeCommon","Decode"+$m,"CoreRefinement",
                  $m+"Refinement","Sealed","Interfaces"] and
      .modules == (.common+[$m+"Contracts",$m+"Correct"]) and
      (. as $p | all(.names[]; $p.theorems[.]==.+"_core" and
          $p.release[.]==.+"_release" and $p.contract[.]==.+"_certified"))' plan >/dev/null
    printf 'import Core%s\n\nopen Windows\n' "$kind" >expected
    for name in $names; do
        printf '\ndef %sSource : %s.Program := ⟨[some ⟨0, [.ret (.%s 7)]⟩], 0⟩\n' \
            "$name" "$kind" "$tag" >>expected
    done
    "$bin" --programs "$model" entries core >got
    cmp expected got
    for name in $names; do
        "$bin" --read "$name" entries core >got
        cmp raw got
        "$bin" --emitted "$name" entries "$here/example.json" >got
        cmp raw got
        file=core/$name.json
        printf '!' >>"$file"
        refuse --programs "$model" entries core
        grep -Fq "digest for $name" error
        refuse --emitted "$name" entries "$file"
        refuse --read "$name" entries core
        rm "$file"
        refuse --programs "$model" entries core
        ln -s ../raw "$file"
        refuse --read "$name" entries core
        refuse --programs "$model" entries core
        rm "$file"
        cp raw "$file"
    done
done
printf '{"mask":{"core":"%s","core":"%s"}}' "$digest" "$digest" >duplicate
refuse --read mask duplicate core
printf '{"mask":{"core":"%s"},"\\u006dask":{"core":"%s"}}' "$digest" "$digest" >duplicate
refuse --emitted mask duplicate raw
ln -s core alias
refuse --programs reader entries alias
touch core/extra
refuse --programs writer entries core
refuse --read ../raw entries core
refuse --plan unknown
refuse --plan writer extra
refuse --emitted mask entries raw extra
echo 'Checked ten Core identities, both module plans and archive refusals.'
