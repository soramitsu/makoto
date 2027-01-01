#!/bin/sh
# Compare the Core and ARM64 model with the Python interpreters in
# core_source.py and core_arm.py. code.s holds the machine words of
# fifteen routines from the linked Norito library and core.json their Core
# functions without source spans. The digests of the theorems and the
# refusals were recorded from the Python interpreters, on the original
# routines and after single changes to an instruction or to Core. This
# check does not run Lean. It leaves its files in a new directory below
# TMPDIR.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/core-equivalence.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
if [ -z "${MAKOTO_CORE_EQUIVALENCE:-}" ]; then
    literal_copy word_terms
    literal_copy core_model
fi
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
model=${MAKOTO_CORE_EQUIVALENCE:-$(literal_build core_equivalence)}
cd "$work"
fail() { echo "$1" >&2; exit 1; }
tab=$(printf '\t')
cp "$here/fixtures/core.json" core
cc -arch arm64 -mmacosx-version-min=13.0 -dynamiclib -Wl,-no_uuid -Wl,-no_fixup_chains \
    -install_name fixture.dylib "$here/fixtures/code.s" -o image
"$reader" ranges image core >ranges

# compare LABEL CORE IMAGE ID DIGEST REASON: a changed input states the
# same changed theorem or is refused for the same reason.
accepted=0 refused=0
compare() {
    status=0
    "$model" "$2" ranges "$3" "$4" x T >out 2>err || status=$?
    if [ "$5" = refused ]; then
        if [ "$6" = - ]; then
            [ "$status" = 1 ] && [ ! -s out ] || fail "accepted $1"
        else
            [ "$status" = 0 ] || fail "no reason for $1"
            printf 'Unsupported: %s\n' "$6" | cmp -s - out || { cat out >&2; fail "other refusal: $1"; }
        fi
        refused=$((refused+1))
    else
        [ "$status" = 0 ] || { cat err >&2; fail "refused $1"; }
        [ "$(shasum -a 256 <out | cut -d' ' -f1)" = "$5" ] || fail "other theorem: $1"
        accepted=$((accepted+1))
    fi
}
while IFS=$tab read -r id name digest; do
    compare "$name" core image "$id" "$digest" -
done <"$here/fixtures/goals"
[ "$accepted" = "$(jq length ranges)" ] || fail 'a routine is missing'
total=$accepted
while IFS=$tab read -r id index word digest reason; do
    offset=$(jq --argjson id "$id" --argjson i "$index" \
        '[.[]|select(.[0]==$id and $i*4<.[3])]|if length==1 then .[0][2]+4*$i else error("routine") end' ranges)
    cp image changed
    printf '%s' "${word#0x}" | sed 's/\(..\)\(..\)\(..\)\(..\)/\4\3\2\1/' | xxd -r -p |
        dd of=changed bs=1 seek="$offset" conv=notrunc 2>/dev/null
    compare "$id $index $word" core changed "$id" "$digest" "$reason"
done <"$here/fixtures/changes"
while IFS=$tab read -r id edit digest reason; do
    jq -c "$edit" core >edited
    compare "$id $edit" edited image "$id" "$digest" "$reason"
done <"$here/fixtures/edits"

# The returns with their visits and the stores into the buffer. Routine 96
# spills to its stack, where the concrete mode keeps literals. The digests
# cover the offsets of the stores, since the linker chooses the addresses.
traces=0
while IFS=$tab read -r id mode digest; do
    "$model" core ranges image "$id" x T "$mode" >out
    sed '$d' out >shown
    start=$(jq --argjson id "$id" '.[]|select(.[0]==$id)|.[1]' ranges)
    tail -n 1 out | jq -c --argjson start "$start" '.stores|=map(.[0]-=$start)' >>shown
    [ "$(shasum -a 256 <shown | cut -d' ' -f1)" = "$digest" ] || fail "other $mode of $id"
    traces=$((traces+1))
done <"$here/fixtures/traces"

malformed=0
for command in 'core ranges image 11 x' 'core ranges image 12 x T' 'core ranges image 999 x T' \
    'core ranges image 11 x T other' 'core ranges image -1 x T' 'core ranges core 11 x T' 'core core image 11 x T' 'ranges ranges image 11 x T'; do
    # shellcheck disable=SC2086
    if "$model" $command >out 2>err || [ -s out ]; then fail "accepted $command"; fi
    malformed=$((malformed+1))
done
for edit in '.+[.[0]]' '.[0][2]=999999999' '.[0][3]=95' '.[0]|=.[:3]' 'map(select(.[0]!=11))'; do
    jq -c "$edit" ranges >bad
    if "$model" core bad image 11 x T >out 2>err || { [ -s out ] && ! grep -q '^Unsupported: ' out; }; then
        [ -s out ] && grep -q '^Unsupported: ' out || fail "accepted ranges $edit"
    fi
    malformed=$((malformed+1))
done
echo "Matched $total theorems, $((accepted-total)) changed theorems, $refused refusals and $traces traces. Rejected $malformed malformed inputs."
