#!/bin/sh
# Differential fixtures captured from the earlier independent generators.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/projection.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/projection
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
refuse() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected output for $1" >&2
        exit 1
    fi
    grep -q 'invalid reconciliation' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}

dd if=/dev/zero of=raw bs=3956 count=1 2>/dev/null
dd if=/dev/zero of=image bs=533048 count=1 2>/dev/null
"$checker" coverage raw "$here/blocks.json" > counts
jq -e '. == {scalar:378,sample:578,pointer_frame_and_abi:33,
  scalar_block_words_including_sharing:{entry:116,regular:61,mixed:105,checked:137}}' counts >/dev/null
"$checker" selector raw > code
matches code 85eba44f41a172e4e03ff29cf1f6bc369e0cd2d0b03f67cc4c090d4ac4427972
"$checker" regular raw "$here/blocks.json" > code
matches code 037eaf58bb5093062a0e3ac088cbe9718aa4f96422ca7fa89b548a2bcbf67243
jq -nc --rawfile ResidualPhysicalStep "$here/../ResidualPhysicalStep.lean" \
    --rawfile ResidualPublicationJump "$here/templates/ResidualPublicationJump.lean.in" \
    '{$ResidualPhysicalStep,$ResidualPublicationJump}' > sources
"$checker" branch "$here/stores.json" sources > code
matches code 145b10afd77507f8d46273291950d6304182af63c218250f004582729b3f359a
"$checker" image raw image > result
head -1 result | jq -e '.image_bytes == 533048 and .batch == 4295248336' >/dev/null
tail -n +2 result > code
matches code fb996629031f7afa4353fefff09a689601b7f8e331468549f22590a4289985e6

jq 'del(.frame)' "$here/blocks.json" > missing
refuse coverage raw missing
jq '.ResidualPhysicalStep = ""' sources > missing
refuse branch "$here/stores.json" missing
refuse selector counts
refuse image raw raw
printf '\001' | dd of=image bs=1 seek=281040 count=1 conv=notrunc 2>/dev/null
refuse image raw image
refuse project raw "$here/blocks.json"
refuse physical raw
refuse flow raw
refuse combined raw "$here/blocks.json" "$here/stores.json" sources
refuse changes raw "$here/changes.json" sources
mkdir job
printf '[[4,"%07912d"]]\n' 0 > unsigned
refuse control-plan unsigned "$here/changes.json" "$here/catalog.json" "$here/.." "$here/.." job
refuse control-report unsigned "$here/changes.json" "$here/catalog.json" "$here/.." "$here/.." job
# Both proof stages require a sealed linked body. The independent reader
# must see the exact 281-word closure and the 77-word adapter.
refuse linked-stage unsigned image code "$here/.." job counts
refuse linked-report unsigned image code "$here/.." job counts
test -z "$(ls -A job)"
printf '\001\002\003\004' | dd of=image bs=1 seek=12416 conv=notrunc 2>/dev/null
printf '\005\006\007\010' | dd of=image bs=1 seek=67980 conv=notrunc 2>/dev/null
"$checker" linked-packet image > packet
jq -e 'length==1 and (.[0][0:4]==[4294979712,4295035276,4295248336,4295252856]) and
   (.[0][4]|length==2248 and startswith("01020304")) and
   (.[0][5]|length==616 and startswith("05060708"))' packet >/dev/null
refuse linked-packet raw
"$checker" image-source image > module
printf '\001' | dd of=raw bs=1 seek=0 count=1 conv=notrunc 2>/dev/null
"$checker" image raw image > projection
tail -n +2 projection > expected
cmp module expected
refuse image-source raw
refuse proof-body residual unsigned "$here/../timed_closure/caller-links.json"

# Projection inputs come from independently checked release identities.
printf '{"fns":[%s{"name":"selector"}]}' "$(printf '%022d' 0 | sed 's/0/0,/g')" > core
core_id=$( { printf 'makoto.core.v1\000'; cat core; } | shasum -a 256 | cut -c1-64)
artifact_id=$( { printf 'makoto.artifact.v1\000'; cat core; } | shasum -a 256 | cut -c1-64)
printf '{"residual":{"core":"sha256:%s"}}' "$core_id" > rows
"$checker" proof-core core rows residual > residual.core
cmp core residual.core
printf '[{"artifact":"sha256:%s"},[[0]],[]]' "$artifact_id" > observations
"$checker" proof-function core observations > function
test "$(cat function)" = '{"name":"selector"}'
test "$("$checker" proof-graph observations)" = '[[0]]'
printf '\n' >> core
refuse proof-core core rows residual
refuse proof-function core observations
refuse proof-delta core
printf '{}' > residual.terms
"$checker" proof-records . > records
jq -e '.residual==[{"name":"selector"},{}]' records >/dev/null

# Stage in import order, even when alphabetical order is different.
"$checker" proof-plan "$here/.." selector > expected
jq -e 'keys_unsorted==["AdaptiveSelector","AdaptiveSelectorTree","AdaptiveSelectorRelease"]' expected >/dev/null
"$checker" proof-plan "$here/.." batch > expected
jq -e 'length==4' expected >/dev/null
"$checker" proof-plan "$here/.." projection > expected
jq -e 'length==20' expected >/dev/null
printf '%s' '{"Z":"import Std\n","A":"import Z\n"}' > example
printf '{"A":["M","read"],"Z":["M",""]}' > prints
"$checker" proof-stage example job > staged
test "$(cat staged)" = "$(printf 'Z\nA')"
refuse proof-stage example job
: >job/Z.log
printf "%s\n" "'NiuePay.M.read' depends on axioms: [propext]" >job/A.log
"$checker" proof-check example prints job > observed
jq -e 'keys_unsorted==["Z","A"] and .Z.theorems==[] and (.A.theorems|length)==1' observed >/dev/null
printf 'warning\n' >>job/Z.log
refuse proof-check example prints job
: >job/Z.log
printf ' ' >>job/A.lean
refuse proof-check example prints job
printf '{"../outside":"bad"}' > invalid
refuse proof-stage invalid job
test ! -e outside.lean
# General axiom allowlist membership does not establish the specific
# dependencies required for these five grouped declarations.
printf '%s' '{"Headroom":"import Std\n"}' >headroom
printf '%s' '{"Headroom":["Batch","hasRoom_iff roomStepEq roomRemaining roomFast headroomBatch"]}' >plan
mkdir exact
"$checker" proof-stage headroom exact >staged
for name in hasRoom_iff roomStepEq roomRemaining roomFast headroomBatch; do
    if test "$name" = roomRemaining; then deps='propext, Quot.sound'
    else deps='propext, Classical.choice, Quot.sound'
    fi
    printf "'NiuePay.Batch.%s' depends on axioms: [%s]\n" "$name" "$deps"
done >correct
cp correct exact/Headroom.log
"$checker" proof-check headroom plan exact >observed
jq -e '.Headroom.theorems | length == 5' observed >/dev/null
for line in 1 2 3 4 5; do
    sed "${line}s/propext, .*Quot.sound/propext/" correct >exact/Headroom.log
    refuse proof-check headroom plan exact
    grep -q 'unexpected proof dependencies' err
done
sh "$here/../residual_verify.sh" --help | grep -q -- '--selector-only'
if sh "$here/../residual_verify.sh" --selector-only --batch-only > out 2> err || [ -s out ]; then
    echo "accepted incompatible residual modes" >&2
    exit 1
fi
printf 'first second' > names
printf "%s\n" "'NiuePay.M.first' does not depend on any axioms" \
    "'NiuePay.M.second' depends on axioms: [propext," " Classical.choice," " Quot.sound]" > log
"$checker" linked-log log M names > result
jq -e 'length==2 and (.[1]|endswith("[propext, Classical.choice, Quot.sound]"))' result >/dev/null
refuse linked-log log Other names
sed 's/propext/sorryAx/g' log > bad
refuse linked-log bad M names
printf 'second first' > names
refuse linked-log log M names
: > empty
test "$("$checker" linked-log empty M empty)" = '[]'
refuse linked-log log M empty
refuse linked-log empty M names
sh "$here/../linked_verify.sh" --help | grep -q -- '--collected'
if sh "$here/../linked_verify.sh" --leading --collected > out 2> err || [ -s out ]; then
    echo "accepted multiple linked load schedules" >&2
    exit 1
fi
sh "$here/../linked_controls.sh" --help | grep -q -- '--lean-bin'
if sh "$here/../linked_controls.sh" --image image --proof job > out 2> err || [ -s out ]; then
    echo "accepted missing Lean installation" >&2
    exit 1
fi
echo 'Reconciliation source fixtures and refusal checks passed'
