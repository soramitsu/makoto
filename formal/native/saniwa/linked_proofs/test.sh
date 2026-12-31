#!/bin/sh
# Refuse unusable goals and bundles before Lean starts. With
# CHECK_LINKED_LEAN=1 also make, replay and exchange a few small proofs with
# the pinned Lean.
#   test.sh [PROGRAM]
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
[ "$#" -le 1 ] || { echo 'usage: test.sh [PROGRAM]' >&2; exit 2; }
if [ "$#" = 1 ]; then exe=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1"); else exe=$(sh "$here/build.sh"); fi
templates=$(CDPATH='' cd -- "$here/.." && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
cd "$work"
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d' ' -f1; }
# Nothing on standard output, status 1 and the expected reason.
reject() {
    reason=$1
    shift
    rc=0
    "$exe" "$@" >unexpected 2>error || rc=$?
    if [ "$rc" != 1 ] || [ -s unexpected ] || ! grep -qF -- "$reason" error; then
        echo "expected '$reason' from $*, got status $rc" >&2
        cat unexpected error >&2
        exit 1
    fi
}

# Two routines `movz w0,#0; ret`, and one that returns 1.
{ printf '\000\000\200\122\300\003\137\326\000\000\200\122\300\003\137\326'; printf '\040\000\200\122\300\003\137\326'; } >image
printf core >core
printf ofuda >ofuda
: >empty
i=$(hash <image)
c=$(hash <core)
s=sha256:$({ printf 'makoto.ofuda.v1\000'; cat ofuda; } | hash)
native() { reason=$1; goals=$2; bundle=$3; reject "$reason" native replay image core ofuda "$goals" "$templates" base "$bundle"; }
goal() { printf '%s' "$1" >goals; native "$2" goals absent; }

reject 'expected tools' native verify image core ofuda goals "$templates" base bundle
reject 'expected tools' native replay image core ofuda goals "$templates" base
reject 'expected tools' native replay image core ofuda goals "$templates" base bundle more
reject 'expected tools' graph replay image goals base
reject 'expected tools' decode a b c
reject 'expected tools' native replay image core '' goals "$templates" base bundle
printf 'not a digest\n' >distribution
reject 'invalid digest of the Lean distribution' tools distribution

unit='{"kind":"Unit","address":0,"offset":0}'
goal '[]' 'expected an object of native goals'
goal '{}' 'missing or duplicate native locations'
goal '{' 'EOF while parsing'
goal '{"a":1}' 'invalid native goal'
goal "{\"a\":$unit,\"b\":$unit}" 'missing or duplicate native locations'
goal "{\"a\":$unit,\"a\":$unit}" 'duplicate field'
goal '{"a":{"kind":"Unit","address":-1,"offset":0}}' 'invalid native goal'
goal '{"a":{"kind":"Unit","address":0.5,"offset":0}}' 'not a signed 64-bit integer'
goal '{"a":{"kind":"Unit","address":0,"offset":17}}' 'truncated routine'
goal '{"a":{"kind":"Unit","address":0,"offset":99}}' 'truncated routine'
goal '{"a":{"kind":"Unit","address":0,"offset":-8}}' 'invalid file offset'
goal '{"a":{"kind":"Unit","address":0}}' 'missing field `offset`'
goal '{"a":{"kind":"Unit","address":0,"offset":0,"proposition":"True"}}' 'unknown field `proposition`'
goal '{"a":{"kind":"unit","address":0,"offset":0}}' 'unknown kind'
goal '{"a":{"kind":"","address":0,"offset":0}}' 'unknown kind'
goal '{"a":{"address":0,"offset":0}}' 'missing kind'
goal '{"a":{"kind":"Span","address":0,"proposition":7}}' 'invalid proposition'
goal '{"a":{"kind":"LengthLoop","address":0,"proposition":"True","value":256}}' 'invalid register'
goal '{"a":{"kind":"LengthLoop","address":0,"proposition":"True"}}' 'missing field `value`'
goal '{"a":{"kind":"Equivalent","address":0,"proposition":"True","binders":-1}}' 'invalid number of inputs'
goal '{"a":{"kind":"Equivalent","address":0,"proposition":"True","binders":2,"rotate_width":16}}' 'unsupported SHA rotation width'
goal '{"a":{"kind":"Equivalent","address":0,"proposition":"True","binders":2,"rotate_width":"32"}}' 'invalid rotation width'
goal '{"a":{"kind":"Guard","address":0,"proposition":"True","value":1}}' 'unknown field `value`'
printf '{"a":%s}' "$unit" >goals
native absent goals absent
printf '{"a":{"kind":"Tail","address":0,"proposition":"True"}}' >goals
reject 'proof template' native replay image core ofuda goals "$work" base absent

# The bundle names the image, Core and certificate and holds one object for
# each goal and no other.
printf '{"z":%s,"a":{"kind":"Unit","address":8,"offset":8}}' "$unit" >goals
bundle() { printf '{"image_sha256":"%s","core_sha256":"%s","source_certificate":"%s","evidence":%s}' "$@" >bundle; }
differs='native evidence bundle does not match the inputs'
two='{"a":"{}","z":"{}"}'
bundle "$c" "$c" "$s" "$two"; native "$differs" goals bundle
bundle "$i" "$i" "$s" "$two"; native "$differs" goals bundle
bundle "$i" "$c" "${s#sha256:}" "$two"; native "$differs" goals bundle
bundle "$i" "$c" "$s" '{"a":"{}"}'; native "$differs" goals bundle
bundle "$i" "$c" "$s" '{"a":"{}","b":"{}","z":"{}"}'; native "$differs" goals bundle
bundle "$i" "$c" "$s" '{"a":"{}","b":"{}"}'; native 'missing evidence for z' goals bundle
bundle "$i" "$c" "$s" '{"a":"{}","z":{}}'; native 'missing evidence for z' goals bundle
bundle "$i" "$c" "$s" '{"a":"{}","a":"{}"}'; native 'duplicate field' goals bundle
bundle "$i" "$c" "$s" '["{}","{}"]'; native 'invalid field `evidence`' goals bundle
bundle "$i" "$c" "$s" "$two,\"more\":1"; native 'expected a bundle of native evidence' goals bundle
printf '{"image_sha256":"%s","core":"%s","source_certificate":"%s","evidence":%s}' "$i" "$c" "$s" "$two" >bundle
native 'invalid field `core_sha256`' goals bundle
native 'EOF while parsing' goals empty

graph() { # REASON EDIT [BUNDLE]
    printf '{"image_sha256":"%s","definitions":"","checks":["True","2 + 2 = 4"],"routines":1,"instructions":2,"transfers":0,"max_rank":0,"probes":0,"imports":[]}' "$i" |
        sed "$2" >lift
    reject "$1" graph replay image lift base "${3:-absent}"
}
graph 'image changed while deriving' "s/$i/$c/"
graph 'empty call-graph image' 's/"True","2 + 2 = 4"//'
graph 'empty call-graph image' 's/"routines":1/"routines":0/'
graph 'invalid field `max_rank`' 's/"max_rank":0/"max_rank":-1/'
graph 'invalid field `checks`' 's/"True"/true/'
graph 'invalid field `imports`' 's/"imports":\[\]/"imports":[1]/'
graph 'missing field `probes`' 's/"probes":0,//'
graph 'unknown field `more`' 's/{/{"more":1,/'
other='call-graph evidence belongs to another image or is incomplete'
printf '{"image_sha256":"%s","objects":["{}","{}"]}' "$c" >objects; graph "$other" '' objects
printf '{"image_sha256":"%s","objects":["{}"]}' "$i" >objects; graph "$other" '' objects
printf '{"image_sha256":"%s","objects":["{}","{}","{}"]}' "$i" >objects; graph "$other" '' objects
printf '{"image_sha256":"%s","objects":["{}",{}]}' "$i" >objects; graph 'expected the text of an evidence object' '' objects
printf '{"image_sha256":"%s","objects":["{}","{}"],"more":1}' "$i" >objects; graph 'expected a bundle of call-graph evidence' '' objects

d=sha256:$i
printf '{"base":' >object
reject 'invalid base, goal or obligation ID' decode "$i" x::pc0#s1.assert.1 "$d" object
reject 'invalid base, goal or obligation ID' decode "$d" x::pc0#s1.assert.1 "$d"0 object
reject W0100 decode "$d" x::pc0#s1.assert.1 "$d" object
reject W0100 decode "$d" x::pc0#s1.assert.1 "$d" empty
ln -s object link
reject 'expected a regular file' decode "$d" x::pc0#s1.assert.1 "$d" link
reject W0009 decode "$d" x::pc0#s1.assert.1 "$d" absent
echo 'Refused unusable goals, bundles and objects before Lean starts.'
[ "${CHECK_LINKED_LEAN:-0}" = 1 ] || exit 0

mkdir base
"$exe" native produce image core ofuda goals "$templates" base made >log
# The recorded logs give the same axioms for main::main, which has this code.
axioms='["Quot.sound", "propext"]'
printf 'Producing z\nProducing a\nSaniwa accepted z at 0x0, axioms %s\nSaniwa accepted a at 0x8, axioms %s\n' \
    "$axioms" "$axioms" | cmp - log
"$exe" native replay image core ofuda goals "$templates" base made | cmp - "$(sed 1,2d log >shown; echo shown)"
jq -cS '.evidence |= {a: .z, z: .a}' made >exchanged
reject 'W0103' native replay image core ofuda goals "$templates" base exchanged
jq -c '.evidence.a |= .[:-1]' made >cut
reject 'W0100' native replay image core ofuda goals "$templates" base cut
# The third routine returns 1, so its statement is false.
printf '{"b":{"kind":"Unit","address":16,"offset":16}}' >false
rc=0
"$exe" native produce image core ofuda false "$templates" base wrong >log 2>error || rc=$?
[ "$rc" = 1 ] && [ ! -e wrong ] && grep -qF 'b: {"code":"W0006"' error
graph absent ''
"$exe" graph produce image lift base ranks >log
printf '{"image_sha256":"%s","imports":[],"instructions":2,"max_rank":0,"objects":2,"probes":0,"rejected_swapped_object":true,"routines":1,"transfers":0}\n' "$i" | cmp - log
"$exe" graph replay image lift base ranks | cmp - log
jq -c '.objects |= reverse' ranks >exchanged
reject 'W0103' graph replay image lift base exchanged
echo 'Made and replayed small proofs and refused exchanged, damaged and false ones.'
