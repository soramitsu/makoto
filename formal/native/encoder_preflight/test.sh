#!/bin/sh
# Compare the encoder preflight claims with those of the retired observer
# in prepared_frame.py. core.json holds frame::payload_start and
# payload::varint_width from the native_string library without their
# source spans. The machine words come from public_preflight. The digests
# and refusals were recorded from the Python observer. This check does not
# run Lean. It leaves its files in a new directory below TMPDIR.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/encoder-preflight.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
if [ -z "${MAKOTO_ENCODER_PREFLIGHT:-}" ]; then
    literal_copy word_terms
    literal_copy core_model
fi
lifter=${MAKOTO_PUBLIC_PREFLIGHT:-$(literal_build release/public_preflight)}
guards=${MAKOTO_ENCODER_PREFLIGHT:-$(literal_build encoder_preflight)}
cd "$work"
fail() { echo "$1" >&2; exit 1; }
tab=$(printf '\t')
words=$native/release/public_preflight
xxd -r -p "$words/encoder.hex" >plan.code
xxd -r -p "$words/checked.hex" >checked.code
xxd -r -p "$words/release.hex" >release.code
printf '["_makoto_13norito_string_7strings_encode",2368,2368,0,660]' >plan.entry
printf '["_makoto_encode_prepared",5356,0,376]' >checked.entry
printf '["_makoto_encode_prepared",6360,0,448]' >release.entry

accepted=0 refused=0
while IFS=$tab read -r mode edit digest reason; do
    jq -c "$edit" "$here/fixtures/core.json" >core
    "$lifter" "$mode" core "$mode.code" "$mode.entry" >plan
    status=0
    "$guards" core plan >claim 2>err || status=$?
    if [ "$digest" = refused ]; then
        [ ! -s claim ] || fail "accepted $mode $edit"
        # Without a reason the claim could not be evaluated at all.
        if [ "$reason" = - ]; then
            [ "$status" = 3 ] || fail "status $status: $edit"
        else
            [ "$status" = 1 ] || fail "status $status: $edit"
            grep -Fqx "$reason" err || { cat err >&2; fail "other refusal: $edit"; }
        fi
        refused=$((refused+1))
    else
        [ "$status" = 0 ] || { cat err >&2; fail "refused $mode $edit"; }
        jq -ej '.[0],"\n",.[1]' claim >text
        [ "$(shasum -a 256 <text | cut -d' ' -f1)" = "$digest" ] || fail "other claim: $mode $edit"
        accepted=$((accepted+1))
    fi
done <"$here/fixtures/claims"

# The operands must name earlier terms and the claim must be a condition.
"$lifter" release "$here/fixtures/core.json" release.code release.entry >plan
"$guards" "$here/fixtures/core.json" plan >claim
malformed=0
for edit in '.[1]=[]' '.[1][-1][1]=0' '.[1][-1][1]=99999' '.[1][-1][0]="other"' '.[1][0]|=.[:3]' '.[0][0]=2' \
    '.[0]|=.[:2]' '.[1]+=[["num",1,0,0]]' 'del(.[2])'; do
    jq -c "$edit" plan >bad
    if "$guards" "$here/fixtures/core.json" bad >claim 2>err || [ -s claim ]; then fail "accepted plan $edit"; fi
    malformed=$((malformed+1))
done
# Only a claim which is no condition is a refusal. An undefined register is
# operand zero, and the observer must not call it one.
for row in '1 .[1]=[]' '1 .[1]+=[["num",1,0,0]]' '3 .[1][-1][1]=0'; do
    jq -c "${row#* }" plan >bad
    status=0
    "$guards" "$here/fixtures/core.json" bad >claim 2>err || status=$?
    [ "$status" = "${row%% *}" ] || fail "status $status: ${row#* }"
    if [ "$status" = 1 ]; then grep -Fqx 'expected a preflight proposition' err || fail 'no reason'; fi
done
if "$guards" plan plan >claim 2>err || [ -s claim ]; then fail 'accepted a plan as Core'; fi
if "$guards" "$here/fixtures/core.json" >claim 2>err || [ -s claim ]; then fail 'accepted a missing plan'; fi
echo "Matched $accepted preflight claims and $refused refusals. Rejected $((malformed+2)) malformed requests."
