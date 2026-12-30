#!/bin/sh
# Compare the encoder frame goals with those of the retired observer in
# prepared_frame.py. The fixtures hold the machine words of the release
# and public encoders and a small encoder for the timed layout. The
# digests, counts, changed words and refusals were recorded from the
# Python observer. This check does not run Lean. It leaves its files in
# a new directory below TMPDIR.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/encoder-frames.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
if [ -z "${MAKOTO_ENCODER_FRAMES:-}" ]; then
    literal_copy word_terms
    literal_copy frame_machine
fi
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_FRAME_EFFECTS=${MAKOTO_FRAME_EFFECTS:-$(literal_build release/frame_effects)}
MAKOTO_PUBLIC_FRAME=${MAKOTO_PUBLIC_FRAME:-$(literal_build release/public_frame)}
MAKOTO_ENCODER_FRAMES=${MAKOTO_ENCODER_FRAMES:-$(literal_build encoder_frames)}
# The driver only needs the RUP reader for proofs.
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-unused}
export MAKOTO_IMAGE_READER MAKOTO_FRAME_EFFECTS MAKOTO_PUBLIC_FRAME MAKOTO_ENCODER_FRAMES MAKOTO_RUP_CHECK
cd "$work"
fail() { echo "$1" >&2; exit 1; }
tab=$(printf '\t')

for kind in timed release public; do
    cc -arch arm64 -mmacosx-version-min=13.0 -dynamiclib -Wl,-no_uuid -Wl,-no_fixup_chains \
        -install_name fixture.dylib "$here/fixtures/$kind.s" -o "$kind.dylib"
    sh "$native/encoder_frame.sh" --state "$kind" "$kind.dylib" >"$kind.packet"
    jq -c --arg kind "$kind" '[.instructions,[.cases[]|if $kind=="timed" then [.name,.visited]
        else [.name,.visited,.caller,.crc,.zero] end]]' "$kind.packet" >counts
    grep "^$kind$tab" "$here/fixtures/counts" | cut -f2 | cmp - counts
    "$MAKOTO_IMAGE_READER" index "$kind.dylib" >"$kind.index"
    "$MAKOTO_ENCODER_FRAMES" symbols "$kind.dylib" "$kind.index" >"$kind.symbols"
done
total=0
while IFS=$tab read -r kind name digest; do
    jq -ej --arg name "$name" '[.cases[]|select(.name==$name)]|if length==1 then .[0].goal else null end' \
        "$kind.packet" >goal
    [ "$(shasum -a 256 <goal | cut -d' ' -f1)" = "$digest" ] || fail "changed goal: $kind $name"
    total=$((total+1))
done <"$here/fixtures/goals"
[ "$total" = "$(jq -s 'map(.cases|length)|add' timed.packet release.packet public.packet)" ]

# Change one instruction at a time. An accepted path must state the same
# changed goal. Every other change must be refused for the same reason.
"$MAKOTO_PUBLIC_FRAME" tasks >public.cases
jq -cn '[["empty",0,1],["small",23,1],["medium",300,2],["large",20000,3]] as $sizes |
    [$sizes[]|.+[false,null]] + [$sizes[]|[.[0]+"-padded",.[1],.[2],true,null]] +
    [["bad-alignment",0,1,false,true],["short-or-oversize",0,1,false,false]]' >release.cases
cp release.cases timed.cases
accepted=0 refused=0
while IFS=$tab read -r kind symbol index word name digest reason; do
    offset=$(jq --arg symbol "$symbol" --argjson i "$index" \
        '[.[]|select(.[0]==$symbol and $i*4<.[2])]|if length==1 then .[0][1]+4*$i else error("symbol") end' \
        "$kind.symbols")
    cp "$kind.dylib" changed
    printf '%s' "${word#0x}" | sed 's/\(..\)\(..\)\(..\)\(..\)/\4\3\2\1/' | xxd -r -p |
        dd of=changed bs=1 seek="$offset" conv=notrunc 2>/dev/null
    jq -c --arg name "$name" 'map(select(.[0]==$name))' "$kind.cases" >cases
    status=0
    sh "$native/encoder_frame.sh" --state "$kind" changed cases >packet 2>err || status=$?
    if [ "$digest" = refused ]; then
        [ "$status" = 1 ] && [ ! -s packet ] || fail "accepted changed $kind $symbol $index"
        if [ "$reason" != - ]; then
            grep -Fqx "$reason" err || { cat err >&2; fail "other refusal: $kind $symbol $index"; }
        fi
        refused=$((refused+1))
    else
        [ "$status" = 0 ] || { cat err >&2; fail "refused changed $kind $symbol $index"; }
        jq -ej '.cases|if length==1 then .[0].goal else null end' packet >goal
        [ "$(shasum -a 256 <goal | cut -d' ' -f1)" = "$digest" ] || fail "other goal: $kind $symbol $index"
        accepted=$((accepted+1))
    fi
done <"$here/fixtures/changes"

# Malformed requests must not produce a goal.
printf '{"cases":[["small",23,1,false,null]],"functions":[],"refusals":{},"partitions":[]}' >request
"$MAKOTO_ENCODER_FRAMES" timed timed.dylib timed.index request >packet
malformed=0
for edit in '.cases[0][2]=0' '.cases[0][2]=4' '.cases[0]|=.[:4]' '.cases[0][3]=1' '.cases[0][1]="23"' \
    '.cases[0][0]=1' 'del(.cases)' '.functions=[["_mk_fn40",[]]]' '.functions=[["absent",[]]]'; do
    jq "$edit" request >bad
    if "$MAKOTO_ENCODER_FRAMES" timed timed.dylib timed.index bad >packet 2>err || [ -s packet ]; then
        fail "accepted request $edit"
    fi
    malformed=$((malformed+1))
done
for command in 'timed timed.dylib timed.index' 'other timed.dylib timed.index request' \
    'timed timed.dylib timed.index request request' 'reachable timed.dylib timed.index absent' \
    'symbols request timed.index'; do
    # shellcheck disable=SC2086
    if "$MAKOTO_ENCODER_FRAMES" $command >packet 2>err || [ -s packet ]; then fail "accepted $command"; fi
    malformed=$((malformed+1))
done
echo "Matched $total frame goals, $accepted changed goals and $refused refusals. Rejected $malformed malformed requests."
