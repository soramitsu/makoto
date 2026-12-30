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
