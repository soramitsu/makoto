#!/bin/sh
# Archived measurements are optional. Use independent modeled inputs here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/archive_mutations
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}
golden() {
    expected=$1
    shift
    "$bin" "$@" >out
    test "$(digest out)" = "$expected"
}

cd "$dir"
# Put similar terms before record_room. Only count-first replacements
# must skip this earlier function. Exercise the room, grouped and count-first layouts.
cat >source <<'SOURCE'
if k == 1 { if n != 0 { let n = count[i]; if c > s {
if has_room(acc, len) { let nh = h + c; flags[i], len - i);
fn record_room(if k == 1 { if n != 0 { let n = count[i]; if c > s {
if s - c != w { add_wide(t.maintenance_collected, c) match a2 {
SOURCE
printf '%s' 't.payment_collected.hi as int + rows' >contract
printf 'CORE\000\377' >artifact
printf '%s' '{"assumptions":[],"core":"sha256:abc","intrinsics":[],"obligations":[{"axioms":[],"depends_on":[],"evidence":"cert","goal":"digest","id":"N0","status":"proved"},{"axioms":[],"depends_on":[],"evidence":"cert","goal":"digest","id":"N1","status":"proved"}],"partial":[],"sources":{"files":[],"tree":"abc"},"summary":{"assumed":0,"open":0,"proved":2,"total":2}}' >receipt
printf '%s' 'if s != c { if s != c {' >matched
printf '%s' 't.6 += u128::from(coll[i])' >room.rs
printf '%s' alternative >reference
printf '%s' witness >witness
printf '%s' kernel.c >kernel.c
printf '%s' kernel.o >kernel.o
cat >manifest <<'MANIFEST'
{
  "z": "\ud83d\ude0c",
  "files": {
    "trials.csv": "14e0ffdc8215c81da0cde40f581237ee35177ddac4f1fc7613cad3004798d25f",
    "other": "3a6eb0790f39ac87c94f3856b2dd2c5d110e6811602261a9a923d3bb23adc8b7"
  },
  "format": 1
}
MANIFEST
cat >axiom <<'LOG'
'NiuePay.X.y' depends on axioms: [propext]
'NiuePay.X.a' does not depend on any axioms
LOG
printf '0,whole,1\n1,whole,2\n' >seeds

# Distinct bytes expose reversed words and preserve non-UTF-8 payloads.
bytes() {
    awk -v n="$1" -v step="$2" -v start="$3" 'BEGIN {
        for (i=0;i<n;i++) printf "\\0%03o", (start + step*i) % 256
    }' >octets
    printf '%b' "$(cat octets)"
}
bytes 308 1 0 >adapter
bytes 128 1 0 >room-body
bytes 1120 13 5 >group-body
for family in room group; do
    { printf 'image prefix\377'; cat "$family-body"; printf '\000image suffix'; } >"$family-image"
done

# 299 LLVM rows, including a CCMP with an independently edited operand.
printf '%s\n' '0000000000001000 <_makoto_23niue_fee_reconciliation_14reconciliation_record_batch>:' >llvm
awk 'BEGIN {
    for (i=0;i<299;i++) {
        if (i==97) {
            printf "%x: fa5b21c0 ccmp x14, x27, #0x0, hs\n",4096+i*4 >>"llvm"
            printf "\\0300\\0041\\0133\\0372"
        } else {
            printf "%x: d65f03c0 ret\n",4096+i*4 >>"llvm"
            printf "\\0300\\0003\\0137\\0326"
        }
    }
}' >octets
printf '%b' "$(cat octets)" >body
golden 4e2aa1340ad8a20a628a755953b9b5afe61c4fa274bf1389e4875657bdff267c project room source contract artifact receipt
golden 05d69bee39d5d776c38b177437b4eb6d50cf28749786797013fb38df7c4b4eef project grouped source contract artifact receipt
golden 0ff7e3af52637290635af74d66d2f23d76f503b2a8b39da6268630179a7281d3 project count source contract artifact receipt
# Carry and payment use different goal comparisons. Preserve the first
# occurrence rule and include a second ID for the duplicate-goal edit.
printf '%s' 'l +% v; l +% v; if s != c { if s != c {' >carry-source
cat >pay-spec <<'SOURCE'
    ensures !conserves(s, c, w) ==> result == 1
    ensures result.code == 7 ==> !shape_ok
    ensures result == 4 && k == 1 ==>
    ensures result == 5 && k == 0 ==>
SOURCE
sed 's/}$/,"toolchain":{"build":"build","saniwa_profile":"makoto-linear\/4"}}/' receipt >carry-receipt
golden 56990f02dd3c39db905bc8859b13b3ce1a0bfc2259602f41a2029cf421f14a14 project carry carry-source contract artifact carry-receipt
golden 29301e9d0ecb8cfa189cb7a764e935e093be5765a178adef0c17776840123f59 project payment carry-source pay-spec artifact carry-receipt
reject 'invalid archive control inputs' project payment carry-source contract artifact carry-receipt
reject 'invalid archive control inputs' project carry carry-source contract artifact receipt
golden 457a7e80b6015395e689956b7fb417e76610494dd8638fb52a457e6c6cf529a6 payment receipt
golden 921b2be1faae1a5a41593775b4e3783dec53480872e90ba2b4f7112e632f6a56 references matched room.rs
golden 8e190cc36b6ab354f0eff2ca252f26d19623723077a4b9d51c1221b83fe28bf7 room room-image room-body kernel.c kernel.o matched
golden 7aca48a1583f6b63d626f24f0656ca067dcb579bf02b992037777ab04ab2c170 grouped group-image group-body witness reference kernel.o package/file.evidence/0001
golden 266c3f4e6292413c5640f376eb79d3dc35428c75d736114bfeb4020e33181f88 listing body llvm
golden 6ae82f4fd3dfbe627e6d771c90d853dd8750340eec8dbd32b72871418680fa42 adapter adapter
golden 80c1a6a067a00a2b869d0277119f12fd9e43e36220977f8a55142bc29aa69376 rehash manifest body trials.csv
golden 52b2fde3f6834ad265bca69f26434c484e5be2a7d40ff23a7dc5397c0c10f1cc ordered manifest body trials.csv
golden 73ff8203f54d0578f6de1c061fc0c957317cfff04cc04c9f10dd80baa97c51ae axiom axiom
golden fcbef87ef015dd7933138f508cdc3d551705879b60961bea0af3b446a3afce8f holdout seeds

reason='invalid archive control inputs'
cat source source >ambiguous
reject "$reason" project room ambiguous contract artifact receipt
reject "$reason" project count source contract artifact manifest
reject "$reason" project grouped source contract artifact source
reject "$reason" payment manifest
reject "$reason" rehash manifest body missing
reject "$reason" ordered manifest body missing
reject "$reason" adapter group-body
reject "$reason" listing body source
reject "$reason" axiom receipt
reject "$reason" holdout receipt
cat room-image room-image >ambiguous
reject "$reason" room ambiguous room-body kernel.c kernel.o matched
reject "$reason" grouped room-image group-body witness reference kernel.o file

# The first added goal follows a shared ID with a different escape.
printf '%s' '{"obligations":[{"id":"\u0061"},{"id":"b"}]}' >earlier
printf '%s' '{"obligations":[{"id":"b","goal":"b"},{"id":"a","goal":"a"},{"id":"c","goal":"c"},{"id":"d","goal":"d"}]}' >later
"$bin" added earlier later >out
jq -e '[.obligations[].goal]==["b","a",("sha256:" + ("0" * 64)),"d"]' out >/dev/null
reject "$reason" added earlier earlier
printf '%s' '{"obligations":[{"evidence":"a"},{"evidence":"b"}]}' >pair
"$bin" reassign pair >out
jq -e '[.obligations[].evidence]==["b","b"]' out >/dev/null
reject "$reason" reassign receipt

cat >inventory <<'MANIFEST'
{
  "commands": [
    [
      "clang",
      "-O3"
    ],
    [
      "cc"
    ]
  ],
  "files": {
    "a": "abc",
    "kernel.o": "pin"
  },
  "platform": "cpu",
  "tools": {
    "kamotsu": "abc"
  }
}
MANIFEST
printf '%s' '{"x":"1"}' >files
golden 66afdd6c769f5d909587afec7df4615a541624545d1e8da424c70df657133589 manifests inventory
golden 66555c2410419d8198e15f52b7adb372807a01a6bd483c3f5ad6a5a49c84197b reindex inventory files
reject "$reason" manifests files
reject "$reason" reindex inventory contract

# Keep file and symbol offsets distinct from virtual addresses.
{ cat room-body; printf 'fn\000wrap\000'; } >linked
printf '%s' '{"addr":1024,"offset":16,"entry":1032,"call":1028,"constants":80,"symbols":128,"batch":"fn","wrapper":"wrap"}' >layout
golden 59733a57e6d77ea0aad7db9b08c6ac25370a7675af403ad85d36b8f2ae5aa5ca images linked layout
golden 3a5434f7eb17a255808c6a3ca0af080333adf0265b3a19723c995786a97a524f carry room-image room-body kernel.c kernel.o
reject "$reason" images room-body layout
reject "$reason" carry ambiguous room-body kernel.c kernel.o
# Two load commands. Only the first byte of the UUID may change.
{
    bytes 16 1 0
    printf '\002\000\000\000'
    bytes 12 1 0
    printf '\001\000\000\000\010\000\000\000'
    printf '\033\000\000\000\030\000\000\000'
} >header
{ cat header; bytes 16 1 0; } >uuid
{ cat header; printf '\001'; bytes 15 1 1; } >expected
"$bin" uuid uuid >out
cmp expected out
reject "$reason" uuid header
reject "$reason" uuid room-body

printf '%s' '{"z":"abc","exit":0,"extra":["\ud83d\ude0c"]}' >gate
golden 9aa3830d2f6e82bad117744445a725402ec88a892aafd7425a879658537497ad chain reference kernel.c kernel.o gate
sed 's/"exit":0/"exit":2/' gate >nonzero
golden c522cff58628d0c0edc38e4c38c0e78ab808c0919f3c42b656f34b1e23a9b68f chain reference kernel.c kernel.o nonzero
reject "$reason" chain reference kernel.c kernel.o files
echo 'Checked receipt, manifest and linked edits, 299 LLVM rows, 79 adapter changes and both timing gates.'


# The archived mutation driver is data. Exercise both declaration forms
# and every generated header through the same reader as the replay.
mkdir -p model/package/rejection model/mutations model/checks
script=model/package/rejection/mutants.py
table=model/checks/mutations.log
prefix=model/mutations
releases=$here/../goal_transitions/releases.json
printf 'baseline\tACCEPTED\texit=0\t0 open\t-\t-\t-\n' >"$table"
owner=reconciliation::record_batch
i=0
while test "$i" -lt 54; do
    i=$((i+1))
    name=case-$i
    if test "$i" -lt 22; then
        printf "    {'name': '%s', 'function': '%s'},\n" "$name" "$owner" >>"$script"
    else
        printf '    dict(\n        name="%s", function="%s"),\n' "$name" "$owner" >>"$script"
    fi
    {
        printf '# mutant: %s\n# function changed: %s\n# exit status: 1\n' "$name" "$owner"
        printf 'front end checked (Core sha256:%064x)\n' "$i"
        printf 'error[K0201]: open obligation \140%s#s1\140 (postcondition)\n' "$owner"
        printf 'error[K0201]: open obligation \140%s#s2\140 (bounds)\n' "$owner"
        printf 'error[K0208]: failed\n'
    } >"$prefix/$name.log"
    printf '%s\tREJECTED\texit=1\t2 open\t2 of %s [bounds x1, postcondition x1]\tK0201x2 K0208x1\t%s#s1 (postcondition), %s#s2 (bounds)\n' \
        "$name" "$owner" "$owner" "$owner" >>"$table"
    case $i in
        38)
            cp "$table" model/checks/source-mutations.log
            test "$("$bin" source-room model)" = 38
            ;;
        43|54)
            if test "$i" = 43; then variant="count"; else variant="delta"; fi
            jq -r --arg key "$variant" '.[$key] |
                "# exit status: 0\n(Core \(.core))\nproof replay accepted all \(.total) obligations (makoto-linear/4)"' \
                "$releases" >"$prefix/baseline.log"
            { echo header; cat "$table"; } >"$prefix/summary.tsv"
            if test "$variant" = count; then test "$("$bin" source-grouped model)" = 43; fi
            reject 'different diagnostic identities' "source-$variant" model "$releases"
            ;;
    esac
done
"$bin" source-row "$prefix/case-1.log" case-1 "$owner" >row
test "$(cat row)" = "$(sed -n '2p' "$table")"
sed 's/record_batch#s2/other#s2/' "$prefix/case-1.log" >bad
reject 'no matching rejection in edited function' source-row bad case-1 "$owner"
sed 's/K0208/K0201/' "$prefix/case-1.log" >bad
reject 'no matching rejection in edited function' source-row bad case-1 "$owner"
sed 's/0001)/0002)/' "$prefix/case-1.log" >bad
mv bad "$prefix/case-1.log"
reject 'repeated mutation Core' source-delta model "$releases"
sed 's/case-54/case-2/' "$script" >bad
mv bad "$script"
reject 'mutation inventory changed' source-delta model "$releases"
echo 'Checked four source-control formats, both release pins and six altered inputs.'
