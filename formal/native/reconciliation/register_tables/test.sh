#!/bin/sh
# Take the register and security parts out of trimmed sources, build both
# records and the Lean module, and change one word at a time. The retired
# readers gave each digest, outcome and refusal.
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
    reader=$tmp/target/debug/register_tables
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
    wanted=$1
    shift
    code=0
    "$reader" "$@" >partial 2>reason || code=$?
    if [ "$code" != 1 ] || [ -s partial ]; then echo "accepted $*" >&2; exit 1; fi
    if ! grep -Fxq "$wanted" reason; then echo "expected $wanted, found $(cat reason)" >&2; exit 1; fi
}
cd "$tmp"
gzip -dc "$here/fixtures/sources.json.gz" >sources
for name in base impdefs model; do jq -j --arg n "$name" '.[$n]' sources >"$name"; done
for name in spans runtime answers context trials trial_answers; do jq -c --arg n "$name" '.[$n]' sources >"$name"; done

"$reader" parts base impdefs model spans >parts
expect parts b76428fe118472952ce29783dc3493ef53c6f263bc8ed45fe836e46598aea77b
"$reader" modes parts >modes
test "$(cut -d' ' -f1 modes | LC_ALL=C sort | uniq -c | awk '{ printf "%s%s %s", sep, $1, $2; sep=" " }')" = '6 generated 5 sail'
"$reader" project parts answers runtime >registers
expect registers d0820870b0dadcd2e27bb643b7c71296071eb6964cd4e190af89d60efab334d9
"$reader" runtime registers | jq -c . | cmp -s - runtime
"$reader" witness registers context >RegisterTables.lean
expect RegisterTables.lean f8abacab76dea0b5ece72313582814a9b7fbde457601bb68286d33bddf776931

# The security decisions use the fields of the same registers.
"$reader" security-parts base impdefs model spans >decisions
expect decisions 5e4a869b2cad85dae2ed63268f9d711c8f9cc002cf07f942ba0e71730ca0da28
jq -c --slurpfile r registers '{context:.,registers:$r[0]}' context >previous
"$reader" security decisions previous >facts
expect facts aadb87c7203425641b86b388a9810ab0a237cb84c734c20db241d23f80b43297
"$reader" security-trials decisions previous trials >replies
expect replies cc9492c21447785f10aadf54ac2b520f18f48723fc64fc8b118a1b05edefecdc

# Each edit replaces the first occurrence of a text in one part. An outcome
# is a refusal or tells whether the program is still the same.
cases=$here/fixtures/cases.json
jq -c 'map([.generated,"",.part,.old,.new])' "$cases" >edits
"$reader" trial-modes parts edits >asked
test "$(($(wc -l <asked)))" = "$(jq length trial_answers)"
"$reader" trials parts trial_answers edits | jq -c '.[]' >outcomes
jq -c '.[].outcome' "$cases" >wanted
n=$(jq length "$cases")
test "$n" -gt 0
if ! cmp -s wanted outcomes; then
    echo 'different outcomes' >&2
    diff wanted outcomes >&2
    exit 1
fi

# Changed inputs and records. The readers gave the same texts.
sed 's/^register SCR_EL3 /register SCR_EL4 /' base >other
refuse 'missing or ambiguous declaration register SCR_EL3 : .+' parts other impdefs model spans
jq -c '.[0]=null' answers >other
refuse 'invalid Arm register path' project parts other runtime
jq -c '.generated_sha256.zVMID_read="0"' registers >other
refuse 'bad body hash' witness other context
jq -c '.controls|=.[1:]' registers >other
refuse 'missing register mutation control' witness other context
jq -c '.sites={}' registers >other
refuse 'wrong register field site' witness other context
jq -c '.source.PSTATE="register PSTATE : Other"' decisions >other
refuse 'wrong physical register' security other previous
jq -c '.code.AArch64_TranslateAddress="void f() { }"' decisions >other
refuse 'wrong C caller sources' security other previous
jq -c '.registers.sail.enumeration={}' previous >other
refuse 'different register projections' security decisions other

# Both Sail sources are UTF-8 throughout. So are the model up to its last
# TLB builder, for the decisions up to the caller, and the 4096 bytes around
# each function with scratch cells. Later text of the model does not count.
printf '/* \377 */\n' >bad
printf '/* \303\251 */\n' >accent
# insert OFFSET FILE puts a text into the model and moves the spans.
insert() {
    { [ "$1" = 0 ] || head -c "$1" model; cat "$2"; tail -c "+$(($1+1))" model; } >other
    jq -c --argjson at "$1" --argjson size "$(($(wc -c <"$2")))" \
        'map_values(map(if .>=$at then .+$size else . end))' spans >moved
}
place() { jq --arg n "$1" ".[\$n][$2]" spans; }
for name in base impdefs; do
    cat "$name" bad >"$name-bad"
    cat "$name" accent >"$name-accent"
done
"$reader" parts base-accent impdefs-accent model spans | cmp - parts
"$reader" security-parts base-accent impdefs-accent model spans | cmp - decisions
for kind in parts security-parts; do
    refuse 'invalid UTF-8 text' "$kind" base-bad impdefs model spans
    refuse 'invalid UTF-8 text' "$kind" base impdefs-bad model spans
    insert 0 bad
    refuse 'invalid UTF-8 text' "$kind" base impdefs other moved
    insert "$(($(wc -c <model)))" bad
    "$reader" "$kind" base impdefs other moved >/dev/null
done
insert 0 accent
"$reader" parts base impdefs other moved | cmp - parts
"$reader" security-parts base impdefs other moved | cmp - decisions
# The next place follows the last builder and comes before the caller.
gap=$(($(place zAArch64_TranslateAddress 0)-1))
test "$gap" -gt "$(jq '[.[][1]]|sort|.[-2]' spans)"
insert "$gap" bad
refuse 'invalid UTF-8 text' parts base impdefs other moved
refuse 'invalid UTF-8 text' security-parts base impdefs other moved
insert "$gap" accent
"$reader" parts base impdefs other moved | cmp - parts
# The 4096 bytes before a function may begin inside a character.
from=$(($(place zTTBR0_EL1_read 0)))
line=$(head -c "$((from-200))" model | wc -l)
at=$(($(head -n "$((line))" model | wc -c)))
for cut in 0 1; do
    { cat accent; awk -v n="$((4096-from+at-6+cut))" \
        'BEGIN { printf "/*"; for (i=5; i<n; i++) printf "."; print "*/" }'; } >long
    insert "$at" long
    test "$(tail -c "+$((from+$(wc -c <long)-4096+1))" other | head -c "$((2-cut))" | od -An -tx1 | tr -d ' \n')" \
        = "$(if [ "$cut" = 0 ]; then echo c3a9; else echo a9; fi)"
    if [ "$cut" = 0 ]; then
        "$reader" parts base impdefs other moved >/dev/null
    else
        refuse 'invalid UTF-8 text' parts base impdefs other moved
    fi
done

# Words of the generated C are ASCII, also in a string.
builder='.code.zAArch64_TLBContextEL20|=sub("\\{";"{"+$word)'
jq -c --arg word '"e";' "$builder" parts >other
"$reader" project other answers runtime >/dev/null
jq -c --arg word '"é";' "$builder" parts >other
refuse 'invalid compiler observations' project other answers runtime

# The site of an assertion counts every line break of Unicode text.
head='function SecurityStateAtEL EL = {'
test "$(grep -Fxc "$head" base)" = 1
broken() {
    printf "$1" >mark
    LC_ALL=C awk -v head="$head" '$0==head { getline mark <"mark"; print $0 mark; next } { print }' base >other
    if cmp -s other base; then echo 'the source did not change' >&2; exit 1; fi
}
for mark in '\013' '\014' '\034' '\035' '\036' '\302\205' '\342\200\250' '\342\200\251' '\r '; do
    broken "$mark"
    refuse 'wrong assertion site in SecurityStateAtEL' security-parts other impdefs model spans
done
for mark in '\r' '\t' '\037' '\302\240' '\342\200\247'; do
    broken "$mark"
    "$reader" security-parts other impdefs model spans >/dev/null
done

# A missing answer counts as a refused mode.
jq -c '.[1:]' answers >other
refuse 'invalid Arm register path' project parts other runtime

# These ended the Python readers with an internal error.
unreadable='unreadable register input'
jq -c '.zSCR_GEN_read[1]-=1' spans >other
refuse 'missing cleanup zSCR_GEN_read' parts base impdefs model other
jq -c '.scratch=[]' registers >other
refuse "$unreadable" witness other context
refuse "$unreadable" other parts
echo "Matched both register records, one module and $n changed parts."
finished=yes
