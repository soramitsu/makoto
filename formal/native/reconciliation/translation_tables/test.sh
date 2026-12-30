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
grep -q . reason
refuse flow project old old snapshot model
refuse flow project old new snapshot snapshot
printf '{}' >none
refuse context project sail c none
because 'missing function zTranslationRegime'
sed 's/cnp = tlbcontext.cnp/cnp = tlbcontext.asid/' sail >other
refuse context project other c spans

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
refuse context observe other body
echo "Matched two projections, two witnesses and $n changed bodies."
finished=yes
