#!/bin/sh
# Replay recorded calls and edit every statement that the plan lists. The
# retired drivers semantics_bodies.py, semantics_flags.py and
# semantics_threaded.py gave the digests and refusals.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$here/..
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/semantics_controls
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
sh "$root/semantics_cases.sh" "$reader" "$here/cases.json" "$here/plan.json"
cd "$tmp"
digest() { shasum -a 256 | cut -c1-64; }
refuse() {
    reason=$1
    shift
    code=0
    "$reader" "$@" >partial 2>log || code=$?
    test "$code" = 1 && test ! -s partial && printf '%s\n' "$reason" | cmp - log
}

# Every edit applies to its module in the checkout.
"$reader" plan "$here/plan.json" >plan
jq -S . "$here/plan.json" >want
jq -S . plan | cmp want -
for section in bodies flags threaded; do
    n=0
    for module in $(jq -r --arg s "$section" '.[$s].proofs[][0]' plan); do
        "$reader" statement "$here/plan.json" "$section" "$n" "$root/$module.lean"
        n=$((n+1))
    done
done >edited
test "$(digest <edited)" = c8d30f63e0e121fa9d608b04cd20a553146576736df54837678fbd197ad3a4dc
: >empty
refuse 'missing control code_injective 0' statement "$here/plan.json" threaded 0 empty
sed 's/SemanticsBodies/semanticsBodies/' "$here/plan.json" >other
refuse 'different bytes for plan.json' plan other

# The part of a module that each theorem needs.
for module in $(jq -r '.flags.modules[], .threaded.modules[]' plan); do
    [ -e "$root/$module.lean" ] || continue
    for theorem in $(sed -n 's/^theorem \([A-Za-z0-9_.]*\).*/\1/p' "$root/$module.lean"); do
        "$reader" until "$root/$module.lean" "$theorem"
    done
done >parts
test "$(digest <parts)" = d6ef5abfe8befe31ead7992deaeab41c9747e604bec4f05f9128b7c45a1e8bd3

# A changed table differs in data and in nothing else.
printf 'def program := #[\n  1,\n  2]\n' >left
printf 'def program := #[\n  1,\n  3]\n' >right
test "$("$reader" table left right)" = ok
refuse 'changed table' table left left
printf 'def changed := #[\n  1,\n  2]\n' >right
refuse 'changed table' table left right
printf 'def program := #[\n  1,\n  2]\nmore\n' >right
refuse 'changed table' table left right

# These proofs must not mention the program.
mkdir apart
printf 'theorem a : programs = p12a := rfl\n' >apart/A.lean
printf 'theorem b : p12 = 1 := rfl\n' >apart/B.lean
test "$("$reader" apart apart A)" = ok
refuse 'use of the program' apart apart A B

printf '{"A.lean":"%s"}\n' "$(digest <apart/A.lean)" >want
"$reader" files apart A.lean | cmp want -
printf '{"A":"%s","B":"%s"}\n' "$(digest <apart/A.lean)" "$(digest <apart/B.lean)" >want
"$reader" digests apart B A | cmp want -
refuse 'bad input C.lean' digests apart C
echo 'Matched the edited statements, the parts of the proofs and the audits.'
finished=yes
