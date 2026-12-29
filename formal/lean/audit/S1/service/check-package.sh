#!/bin/sh
# Bind the checked-in Lean literals and synthetic archives independently
# of a Windows installation. No theorem, binary or signature is verified.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${S1_SERVICE_DRIVER:-}" ]; then
    sh "$here/build.sh" "$tmp"
    S1_SERVICE_DRIVER=$tmp/target/debug/s1_service
fi
case $S1_SERVICE_DRIVER in /*) ;; *) S1_SERVICE_DRIVER=$PWD/$S1_SERVICE_DRIVER;; esac
export S1_SERVICE_DRIVER
if [ -z "${S1_CONTRACTS:-}" ]; then S1_CONTRACTS=$(sh "$here/../service_build.sh" s1_contracts "$tmp"); fi
case $S1_CONTRACTS in /*) ;; *) S1_CONTRACTS=$PWD/$S1_CONTRACTS;; esac
export S1_CONTRACTS
driver=$S1_SERVICE_DRIVER
cd "$here/.."

reject() {
    message=$1
    shift
    if "$@" > "$tmp/out" 2>&1; then echo "Unexpected acceptance of $*" >&2; exit 1; fi
    grep -Fq "$message" "$tmp/out" || { cat "$tmp/out" >&2; exit 1; }
}
tag() {
    hash=$({ printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | shasum -a 256 | cut -d ' ' -f 1)
    printf 'sha256:%s\n' "$hash"
}

printf 'def x : List UInt8 := Steps.unpack 3 0x123\n' > "$tmp/small"
printf '\043\001\000' > "$tmp/want"
"$driver" literal x "$tmp/small" > "$tmp/got"
cmp "$tmp/want" "$tmp/got"
"$driver" literal core EscapeComplete.lean > "$tmp/escape"
jq -e '.package == "escape"' "$tmp/escape" > /dev/null
[ "$("$driver" reader "$tmp/escape" EscapeComplete.lean)" = "$(tag core "$tmp/escape")" ]
size=$(wc -c < "$tmp/escape")
dd if="$tmp/escape" of="$tmp/short" bs=1 count=$((size-1)) 2>/dev/null
{ cat "$tmp/escape"; echo; } > "$tmp/long"
sed 's/escape/other/g' "$tmp/escape" > "$tmp/other"
for changed in short long other; do
    reject 'different escape Core' "$driver" reader "$tmp/$changed" EscapeComplete.lean
done

jq -n '{examples:[range(1;5) | {name:{module:"bank",name:"@example\(.)"}}]}' > "$tmp/program"
jq -n '[range(1;5) as $n | range(1;3) | "bank::@example\($n)#d.example.\(.)"]' > "$tmp/ids"
"$driver" examples "$tmp/program" "$tmp/ids"
for edit in '.[:-1]' '.+.[0:1]' 'reverse' '.[0:1]+.[0:7]' '.[7]="bank::other#d.example.2"'; do
    jq "$edit" "$tmp/ids" > "$tmp/changed"
    reject 'different transfer examples' "$driver" examples "$tmp/program" "$tmp/changed"
done

mkdir "$tmp/octet.evidence"
"$driver" literal core OctetData.lean > "$tmp/core"
core=$(tag core "$tmp/core")
for i in 0 1; do
    "$driver" literal "file$i" OctetEvidence.lean > "$tmp/file"
    evidence=$(tag evidence "$tmp/file")
    jq --arg evidence "$evidence" \
        '{id,class:"postcondition",goal,evidence:$evidence,axioms:[],status:"proved"}' "$tmp/file" >> "$tmp/goals"
    cp "$tmp/file" "$tmp/octet.evidence/${evidence#sha256:}"
done
jq -n --arg core "$core" --slurpfile receipt "$tmp/file" --slurpfile goals "$tmp/goals" \
    '{package:{name:"octet"},codegen:{target:"x86_64-pc-windows-msvc"},core:$core,
      base:$receipt[0].base,obligations:$goals,assumptions:[]}' > "$tmp/base"
pack() {
    jq "$1" "$tmp/base" > "$tmp/octet.ofuda"
    rm -f "$tmp/octet.zip"
    (cd "$tmp" && zip -q octet.zip octet.ofuda octet.evidence/*)
}
set -- sh "$here/package.sh" octet "$tmp/octet.zip" OctetData.lean OctetEvidence.lean
pack '.'
"$@" > "$tmp/report"
jq -e --slurpfile packet "$tmp/base" \
    '.core==$packet[0].core and .evidence==[$packet[0].obligations[].evidence]' "$tmp/report" > /dev/null
pack '.obligations |= .[:-1]'
reject 'boundary obligation count' "$@"
for edit in '.obligations |= reverse' '.base=.core' '.obligations[0].status="open"' \
            '.obligations[1].axioms=["new"]' '.obligations[1].class="example"'; do
    pack "$edit"
    reject 'wrong boundary claim' "$@"
done
pack '.core=.base'
reject 'wrong subject' "$@"
printf ' ' >> "$tmp/octet.evidence/${evidence#sha256:}"
pack '.'
reject 'changed boundary certificate' "$@"
echo 'Checked Escape bytes, ordered Transfer examples and both Octet claims with refusal controls.'

# Keep the receipt binding separate from the Lean computation. Build a
# synthetic ten-function inventory with exactly the original row sizes,
# then compare each emitted byte stream with its independent input.
mkdir "$tmp/transfer.evidence" "$tmp/want-rows"
jq '. + {package:"transfer",fns:[range(0;10)|{name:{module:"bank",name:"f\(.)"}}]}' \
   "$tmp/program" > "$tmp/want-rows/core.json"
tagged=$(tag core "$tmp/want-rows/core.json")
printf '%s\n' 0 0 0 0 0 0 1 2 2 15 > "$tmp/want-rows/counts"
jq -nr --slurpfile ids "$tmp/ids" \
    '[0,0,0,0,0,0,1,2,2,15] as $n | (range(0;10) as $i | range(0;$n[$i]) |
     "\($i).\(.) postcondition bank::f\($i)#s\(.).postcondition.1"),
     ($ids[0][] | "- example \(.)")' > "$tmp/index"
while read -r row class id; do
    jq -cn --arg id "$id" \
        '{id:$id,base:"base",goal:("goal-"+$id),profile:"makoto-linear/3",translation:"direct"}' > "$tmp/file"
    evidence=$(tag evidence "$tmp/file")
    jq --arg evidence "$evidence" --arg class "$class" \
        '{id,class:$class,goal,evidence:$evidence,axioms:[],status:"proved"}' "$tmp/file" >> "$tmp/obligations"
    cp "$tmp/file" "$tmp/transfer.evidence/${evidence#sha256:}"
    if [ "$row" != - ]; then cp "$tmp/file" "$tmp/want-rows/$row.cert"; fi
done < "$tmp/index"
jq -n --arg core "$tagged" --slurpfile goals "$tmp/obligations" \
    '{package:{name:"transfer"},codegen:{target:"aarch64-pc-windows-msvc"},toolchain:{ukehi_rules:1},
      core:$core,base:"base",obligations:$goals,assumptions:[]}' > "$tmp/transfer.ofuda"
(cd "$tmp" && zip -q transfer.zip transfer.ofuda transfer.evidence/*)
sh "$here/package.sh" transfer "$tmp/transfer.zip" "$tmp/want-rows/core.json" "$tmp/rows" > "$tmp/report"
diff -r "$tmp/want-rows" "$tmp/rows"
jq -e --arg core "$tagged" --slurpfile ids "$tmp/ids" \
    '.core==$core and .counts==[0,0,0,0,0,0,1,2,2,15] and .examples==$ids[0]' "$tmp/report" > /dev/null
for edit in '.toolchain.ukehi_rules=true' '.assumptions=["new"]' '.obligations|=reverse' \
    'del(.obligations[0])' '.obligations[4]=.obligations[3]' '.obligations[0].status="open"' \
    '.obligations[7].evidence=.obligations[8].evidence' '.obligations[19].goal="different"'; do
    jq "$edit" "$tmp/transfer.ofuda" > "$tmp/changed"
    out=$(mktemp -d "$tmp/changed.XXXXXXXX")
    reject 'invalid S1 service inputs' "$driver" transfer "$tmp/changed" \
        "$tmp/transfer.evidence" "$tmp/want-rows/core.json" "$out"
done
echo 'Matched 22 Transfer inputs and refused altered profiles, assumptions, rows and receipts.'
