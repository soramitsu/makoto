#!/bin/sh
# Portable controls for the Windows process gate. Compare the launch plan
# and byte observations independently of compiler and target execution.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0)
        cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
        "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
        bin=$tmp/target/debug/release_gate ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
refuse() {
    status=0
    "$bin" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || ! grep -Fq 'invalid Windows release input' error; then
        echo "expected refusal for $*" >&2
        exit 1
    fi
}
hex() { od -An -v -tx1 "$1" | tr -d ' \n'; }

for suite in transfer:6 search:8 divrem:9 mask:3 codec:8 fill:6 ledger:5 octet:2 workspace:6 pair:2 escape:2; do
    n=${suite#*:}
    name=${suite%:*}
    jq -cn --argjson n "$n" '
       [range($n)|{kind:(if .==0 then "test" else "example" end),name:tostring,
                   mode:"interpreter",passed:true}] as $cases |
       $cases[], ($cases[]+{mode:"native",skipped:false}), {kind:"status",component:"Native"}' >log
    test "$("$bin" suite "$name" log)" = "$n"
    tail -1 log >bad
    refuse suite "$name" bad
    if [ "$name" = mask ]; then cp log mask; fi
done
for edit in '.[5].skipped=true' '.[5].passed=false' '.[5].name="1"' '.[5].mode="interpreter"' \
        'del(.[5].skipped)' 'del(.[2],.[5])' 'del(.[6])' '.[3].kind="example"' '.[5].passed=1'; do
    jq -sc "$edit|.[]" mask >bad
    refuse suite mask bad
done
refuse suite missing mask

"$bin" prefixes >plan
jq -e 'length == 257 and all(.[:256][];length==256) and (.[256]|length)==257' plan >/dev/null
mkdir blocks
jq -r '.[][]' plan >prefixes
# The reference uses stream length and lexical position. It does not
# consume a status supplied by the Makoto program under test.
LC_ALL=C awk '
    NR <= 65536 {
        a=int((NR-1)/256); b=(NR-1)%256
        if ($0 != sprintf("%02x%02x",a,b)) exit 1
        printf "%c", (a<b ? 256-b+a : a-b) > ("blocks/" a)
        if (b==255) close("blocks/" a)
        next
    }
    NR <= 65792 {
        a=NR-65537
        if ($0 != sprintf("%02x",a)) exit 1
        printf "%c", (a<7 ? 249+a : a-7) > "blocks/256"
        next
    }
    NR == 65793 && $0 == "" {printf "%c",16 > "blocks/256"; next}
    {exit 1}
    END {if (NR!=65793) exit 1}
' prefixes
: >empty
i=0
while [ "$i" -le 256 ]; do
    "$bin" block "$i" "blocks/$i" empty empty >>observed
    i=$((i+1))
done
test "$(wc -c <observed)" -eq 65793
test "$(shasum -a 256 observed | cut -d' ' -f1)" = 3939c501509adb7c121268d6fa0f5fe954397388d99b139f3fa12c2aa76df35e
cp blocks/0 bad
printf '\001' | dd of=bad bs=1 conv=notrunc 2>/dev/null
refuse block 0 bad empty empty
refuse block 0 empty empty empty
refuse block 257 blocks/256 empty empty
printf x >noise
refuse block 0 blocks/0 noise empty
refuse block 0 blocks/0 empty noise

# Public fixture approvals are detached signatures only. Operator policy
# bytes come from a separate, validated six-policy input.
reviews=$repo/scripts/windows-reviews
"$bin" unpack public "$reviews/signatures.json" >ok
test "$(find public -type f | wc -l)" -eq 13
signer=$(jq -r .reviewer "$reviews/signatures.json")
jq -r '.approvals[]|[.digest,.signature]|@tsv' "$reviews/signatures.json" >list
while read -r digest signature; do
    test "$(hex "public/$digest/$signer.sig")" = "$signature"
done <list
for edit in 'del(.approvals.echo)' '.approvals.files.digest="../escape"' \
            '.reviewer="../escape"' '.approvals.gate.signature="ff"' '.approvals.gate.digest=.approvals.echo.digest'; do
    jq -c "$edit" "$reviews/signatures.json" >invalid
    refuse unpack rejected invalid
    test ! -e rejected
done
jq -cn 'reduce ["console","crypto","echo","files","gate","tls"][] as $n
    ({}; .[$n]=("# "+$n+"\r\n[specification]\r\n"))' >policies
jq -cn '("a"*64) as $a | ("b"*64) as $b |
    {($a):{($a):("10"*64),($b):("23"*64)},($b):{($a):("45"*64)}}' >groups
mkdir operator
for edit in '{}' '{"../escape":{}}' '.[]["../escape"]=("aa"*64)' '.[][]="ff"' '.[][]=null'; do
    jq -c "$edit" groups >invalid
    refuse operator operator policies invalid
    test -z "$(ls -A operator)"
done
"$bin" operator operator policies groups >ok
test "$(find operator/policies -type f | wc -l)" -eq 6
test "$(find operator/signatures -type f | wc -l)" -eq 3
for file in operator/policies/*.toml; do
    name=${file##*/}
    jq -jr --arg key "${name%.toml}" '.[$key]' policies >expected
    cmp expected "$file"
done
for file in operator/signatures/*/*.sig; do
    key=${file##*/}
    dir=${file%/*}
    sig=$(jq -r --arg d "${dir##*/}" --arg k "${key%.sig}" '.[$d][$k]' groups)
    test "$(hex "$file")" = "$sig"
done
refuse operator operator policies groups

# Reproducing a different lock, subject, executable, Ofuda or witness
# must not authorize the archived generation.
mkdir -p pkg/generation/gate.evidence zip
printf '{"package":"gate"}' >pkg/subject.json
printf lock >pkg/Kamotsu.lock
printf 'MZ\000PE' >pkg/generation/gate.exe
printf certificate >pkg/generation/gate.ofuda
printf witness >pkg/generation/gate.evidence/pin
cp pkg/subject.json pkg/Kamotsu.lock pkg/generation/gate.exe pkg/generation/gate.ofuda pkg/generation/gate.evidence/pin zip/
printf '["gate.exe","gate.ofuda","gate.evidence/pin"]' >names
set -- compare pkg pkg/generation names zip/subject.json zip/Kamotsu.lock zip/gate.exe zip/gate.ofuda zip/pin
"$bin" "$@" >subject
cmp pkg/subject.json subject
for file in zip/*; do
    cp "$file" original
    printf '!' >>"$file"
    refuse "$@"
    mv original "$file"
done
touch pkg/generation/extra
refuse "$@"
rm pkg/generation/extra
printf '["gate.exe","gate.ofuda","gate.exe"]' >names
refuse "$@"
echo 'Checked eleven native suites, 65,793 pair prefixes, 13 fixture approvals and five reproduced release files.'
