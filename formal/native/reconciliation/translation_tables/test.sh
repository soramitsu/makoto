#!/bin/sh
# Read the bodies of both revisions and of a generated model. Then change
# one word at a time. The retired readers gave each digest and refusal.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# With a trap, /bin/sh of macOS ends with status 0 after an unset variable or
# a syntax error. Only a run that reached its end counts.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/translation_tables
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
expect() {
    if [ "$(digest <"$1")" != "$2" ]; then echo "$1 differs" >&2; exit 1; fi
}
refuse() {
    code=0
    "$reader" "$@" >partial 2>reason || code=$?
    if [ "$code" != 1 ] || [ -s partial ]; then echo "accepted $*" >&2; return 1; fi
}
because() {
    if ! grep -Fxq "$1" reason; then echo "expected $1, found $(cat reason)" >&2; exit 1; fi
}
cd "$tmp"
gzip -dc "$here/fixtures/bodies.json.gz" >bodies

# Both projections run their controls. A changed body has to give another
# table or a refusal there.
for name in old new snapshot model; do
    jq -j --arg n "$name" '"/* lead */\n"+.flow[$n]+"\n\n"' bodies >"$name"
done
"$reader" flow project old new snapshot model >flow
expect flow d3b84810c8756cd662fdaeb505f03ac37119c8493ecf3ab44a9e4a11215684d6
jq -cS '{controls,current,output}' flow >part
"$reader" flow current new model | jq -c . | cmp - part
refuse flow current old model
because 'different new address effects'
"$reader" flow witness flow >AddressInstances.lean
expect AddressInstances.lean 6493fc20a76ef74efa985491c761ca496904c2445bdd95f0a276094180025f25
jq -j '"/* lead */\n"+(.context.sail|join("\n\n"))+"\n"' bodies >sail
jq -j '"#include \"sail.h\"\n"+(.context.c|join("\n\n"))+"\n"' bodies >c
names='["TranslationRegime","AArch64_GetS1TLBContext","AArch64_TLBContextEL3","AArch64_TLBContextEL2",
    "AArch64_TLBContextEL20","AArch64_TLBContextEL10","AArch64_GetTranslationStartInfo"]'
# These are the offsets that compiler_views index prints for the same text.
jq -c --argjson n "$names" '.context.c as $t | reduce range(7) as $i ({at:18,out:{}};
    ($t[$i]|length) as $k | .out["z"+$n[$i]]=[.at,.at+$k] | .at+=$k+2) | .out' bodies >spans
"$reader" context project sail c spans >context
expect context 897acb1712cfd99ee8747bf5dd66c1b57b1d5bf56a16918a1086853e0106acbb
"$reader" context witness context >ContextTables.lean
expect ContextTables.lean 475d972d82224d3efa48222341f43e03e754bbbb21fe31b687e47b3dc95c5b7f

# An edit holds the changed text, an offset, the number of removed bytes
# and the new ones.
cases=$here/fixtures/cases.json
jq -r '.[]|[.part,.name,.sha256//"-"]|@tsv' "$cases" >rows
n=0
while read -r part name table; do
    jq -c --argjson i "$n" --slurpfile c "$cases" '$c[0][$i] as $e
        | def change: .[0:$e.at]+$e.text+.[$e.at+$e.drop:];
        if $e.part=="flow" then .flow[$e.name]|change else .context[$e.name]|.[$e.body]|=change end' bodies >changed
    if [ "$part" = flow ]; then jq -j . changed >body; else cp changed body; fi
    case $name in snapshot | model | c) form=c ;; *) form=sail ;; esac
    if [ "$table" = - ]; then
        refuse "$part" observe "$form" body &&
        jq -r --argjson i "$n" '.[$i].refusal' "$cases" | cmp -s - reason
    else
        "$reader" "$part" observe "$form" body >rows.json &&
        test "$(digest <rows.json)" = "$table"
    fi || { echo "case $n differs" >&2; exit 1; }
    n=$((n+1))
done <rows
test "$n" = "$(jq length "$cases")"
test "$n" -gt 0

# Each side has to be there once, and both have to agree.
cat old old >twice
refuse flow project twice new snapshot model
because 'too many values to unpack (expected 1)'
refuse flow project old old snapshot model
because 'different new address effects'
refuse flow project old new snapshot snapshot
because 'different new address effects'
printf '{}' >none
refuse context project sail c none
because 'missing function zTranslationRegime'
sed 's/cnp = tlbcontext.cnp/cnp = tlbcontext.asid/' sail >other
refuse context project other c spans
because 'wrong translation payload'

# Each Sail source is UTF-8 throughout, also outside the functions, and the
# wrapper is ASCII. Comments show it, since the readers skip them.
printf '/* \377 */\n' >bad
printf '/* \303\251 */\n' >accent
for name in old new sail; do
    cat "$name" bad >"$name-bad"
    cat "$name" accent >"$name-accent"
done
"$reader" flow project old-accent new-accent snapshot model | cmp - flow
"$reader" flow current new-accent model | jq -c . | cmp - part
"$reader" context project sail-accent c spans | cmp - context
refuse flow project old-bad new snapshot model
because 'invalid UTF-8 text'
refuse flow project old new-bad snapshot model
because 'invalid UTF-8 text'
refuse flow current new-bad model
because 'invalid UTF-8 text'
refuse context project sail-bad c spans
because 'invalid UTF-8 text'
for name in snapshot model; do
    test "$(grep -c '^{$' "$name")" = 1
    LC_ALL=C awk '{ print } $0=="{" { print "/* e */" }' "$name" >"$name-plain"
    LC_ALL=C awk '{ print } $0=="{" { while ((getline line <"accent") > 0) print line }' "$name" >"$name-accent"
done
"$reader" flow project old new snapshot-plain model-plain | cmp - flow
refuse flow project old new snapshot-accent model
because 'C text outside ASCII'
refuse flow project old new snapshot model-accent
because 'C text outside ASCII'
refuse flow current new model-accent
because 'C text outside ASCII'

# A witness follows its record. Lean decides whether the rows are right.
jq -c '.sail.contexts[0][2]="cnp01"' context >record
"$reader" context witness record >Changed.lean
if cmp -s Changed.lean ContextTables.lean; then
    echo 'a changed record gives the same module' >&2
    exit 1
fi
jq -c '.sail.contexts[0][2]="a b"' context >record
refuse context witness record
because 'bad constructor'
jq -c '.current[7][0]="other"' flow >record
refuse flow witness record
because 'invalid address operation'
jq -c 'del(.output[383])' flow >record
refuse flow witness record
because 'incomplete address coverage'
refuse flow other old
because 'unreadable translation input'
refuse context observe other body
because 'unreadable translation input'

# The security decisions, with the fields that register_tables reads.
gzip -dc "$here/fixtures/decisions.json.gz" >inputs
for name in parts facts edits others; do jq -c --arg n "$name" '.[$n]' inputs >"$name"; done
"$reader" security trees parts >trees
expect trees 30cdb66a087f1b34f7a9123c418a8632bdff1edbb0526cbb0ea3b1782f2407c4
"$reader" security project parts facts >security
expect security 24f02ac0bc7b895957522a2893194d146700e8e6808aa3a15c80fed1c1590fb1
"$reader" security witness security >SecurityTables.lean
expect SecurityTables.lean 82488882f05d8c646ab2705a6fa59a44f7b9e4b7a35339edfbe906cd82145293
"$reader" security replies parts edits others >replies
expect replies 0295670c3b030a99e4efb669e1f49399bdc64925473f06116f86facca138e61b
jq -c '.layout.sail.rme+=1' facts >other
refuse security project parts other
because 'security trees or layouts disagree'

# Only a refusal of an edited program counts as null. The Python reader
# ended with an exception of its own for a part that is missing, a call
# without its argument and a C function that ends too early.
printf '[null]' >none
edit() { jq -c --arg s "$1" --arg p "$2" "[[(if \$s==\"code\" then \"generated\" else \"sail\" end),\$p,\"program\",(.[\$s][\$p]|$3)]]" parts >own; }
edit source SecurityStateAtEL 'gsub("ELUsingAArch32\\(EL[23]\\)";"ELUsingAArch32(EL1)")'
"$reader" security replies parts own none >other
test "$(cat other)" = '[null]'
edit source SecurityStateAtEL 'gsub("ELUsingAArch32\\(EL[23]\\)";"ELUsingAArch32()")'
refuse security replies parts own none
because 'unreadable translation input'
edit code SecurityStateAtEL 'sub("\\}\\s*$";"")'
refuse security replies parts own none
because 'unreadable translation input'
edit code EL2Enabled .
jq -c 'del(.code.IsSecureBelowEL3)' parts >other
refuse security replies other own none
because 'unreadable translation input'
cases=$here/fixtures/security.json
jq -r '.[]|.sha256//"-"' "$cases" >rows
m=0
while read -r tree; do
    jq -c --argjson i "$m" --slurpfile c "$cases" '$c[0][$i] as $e
        | (if $e.generated then "code" else "source" end) as $s
        | .[$s][$e.part]|=.[0:$e.at]+$e.text+.[$e.at+$e.drop:]' parts >changed
    if [ "$tree" = - ]; then
        refuse security trees changed && jq -r --argjson i "$m" '.[$i].refusal' "$cases" | cmp -s - reason
    else
        "$reader" security trees changed >other && test "$(digest <other)" = "$tree"
    fi || { echo "security case $m differs" >&2; exit 1; }
    m=$((m+1))
done <rows
test "$m" = "$(jq length "$cases")"
test "$m" -gt 0

# Records that are no decisions. Each has to be refused for its own reason.
cat >broken <<'EOF'
[["el3","unsafe text!","bad leaf"],["el2",["generic","mode64"],"bad test"],
 ["current",["pstate","root"],"need four levels"],["current",["bad","root","root"],"bad test"],
 ["current",[],"empty tree"],["layout",{},"bad security schema"],["legacy",[32,1],"bad field"],
 ["ns",[0,false],"bad field"],["nse",[63,2],"bad field"],["rme",258,"bad feature"]]
EOF
jq -c --slurpfile b broken '. as $r|[$b[0][]|. as $e|
    if $e[0]|IN("el2","el3","current","layout") then [$e[0],($e[1]|tostring),($r|.sail[$e[0]]=$e[1])]
    else [$e[0],($e[1]|tostring),($r|.sail.layout[$e[0]]=$e[1])] end]' security >malformed
for i in 0 1 2 3 4 5 6 7 8 9; do
    jq -c --argjson i "$i" '.[$i][2]' malformed >record
    refuse security witness record
    because "$(jq -r --argjson i "$i" '.[$i][2]' broken)"
done
"$reader" security malformed malformed >labels
test "$(jq -c 'map(.[0:2])' malformed)" = "$(cat labels)"
jq -c --slurpfile r security '.+[["none","a valid record",$r[0]]]' malformed >other
refuse security malformed other
because 'accepted malformed security evidence'
refuse security other parts
because 'unreadable translation input'
echo "Matched three projections, three witnesses and $((n+m)) changed bodies."
finished=yes
