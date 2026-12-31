#!/bin/sh
# Compare the encoder frame goals with those of the retired observer in
# prepared_frame.py. The fixtures hold the machine words of the release
# and public encoders and a small encoder for the timed layout. The
# digests, counts, changed words and refusals were recorded from the
# Python observer. In fixtures/changes "-" stands for a refusal with other
# words. "unobserved" marks a path which ends without a refusal, usually
# because it reads an unset register or stack slot. Python raised KeyError
# or AttributeError there. This check does not run Lean. It leaves its
# files in a new directory below TMPDIR.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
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
        observed=yes
        if grep -q 'ended with status 3$' err; then observed=no; fi
        case $reason in
            unobserved) [ "$observed" = no ] || fail "refused $kind $symbol $index" ;;
            *) [ "$observed" = yes ] || fail "no reason: $kind $symbol $index" ;;
        esac
        case $reason in
            unobserved|-) ;;
            *) grep -Fqx "$reason" err || { cat err >&2; fail "other refusal: $kind $symbol $index"; } ;;
        esac
        # Keep one release control of each sort for the driver below.
        if [ "$kind" = release ]; then
            sort=refused
            if [ "$observed" = no ]; then sort=unobserved; fi
            cp changed "control.$sort"
            jq -c '{label:"control",last:true,case:.[0]}' cases >"header.$sort"
        fi
        refused=$((refused+1))
    else
        [ "$status" = 0 ] || { cat err >&2; fail "refused changed $kind $symbol $index"; }
        jq -ej '.cases|if length==1 then .[0].goal else null end' packet >goal
        [ "$(shasum -a 256 <goal | cut -d' ' -f1)" = "$digest" ] || fail "other goal: $kind $symbol $index"
        if [ "$kind" = release ]; then
            cp changed control.stated
            jq -c '{label:"control",last:true,case:.[0]}' cases >header.stated
        fi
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
# The callee of a timed call must be an instruction symbol. Put its name in
# an empty section at the same address, as a linked image can.
for name in _mk_fn40 _mk_pending_read_29_1; do
    jq -c --arg name "$name" --slurpfile rows timed.symbols '.sections[.text] as $text |
        ([$rows[0][]|select(.[0]==$name)|$text[2]+.[1]-$text[4]]|if length==1 then .[0] else error("symbol") end) as $at |
        .sections[2]|=(.[2]=$at|.[3]=0|.[4]=$at) | .symbols|=map(if .[2]==$at then .[3]=2 else . end)' \
        timed.index >moved
    if cmp -s timed.index moved; then fail "did not move $name"; fi
    status=0
    "$MAKOTO_ENCODER_FRAMES" timed timed.dylib moved request >packet 2>err || status=$?
    [ "$status" = 1 ] && [ ! -s packet ] && grep -Fqx 'not an instruction symbol' err || fail "accepted $name"
    malformed=$((malformed+1))
done

# A control counts as rejected only when a checker refuses it. Stand-ins
# supply the changed images and Lean.
mkdir tools
printf '#!/bin/sh\n[ "$*" != "env which cadical" ] || echo /bin/sh\n' >tools/lake
printf '#!/bin/sh\ncat "%s/header" "%s/control"\n' "$work" "$work" >controls
chmod +x tools/lake controls
# mutations SORT PATH: run the release controls with one changed image.
mutations() {
    cp "control.$1" control
    cp "header.$1" header
    status=0
    PATH=$2 MAKOTO_ENCODER_CONTROLS=$work/controls \
        sh "$native/encoder_frame.sh" --mutations --release release.dylib >packet 2>err || status=$?
}
mutations refused "$work/tools:$PATH"
[ "$status" = 0 ] && [ "$(cat packet)" = 'Rejected control' ] || { cat err >&2; fail 'accepted the refused control'; }
mutations unobserved "$work/tools:$PATH"
[ "$status" = 1 ] && [ ! -s packet ] || fail 'counted an unobserved control'
# Lean has to print a counterexample. A time limit, a crash and an accepted
# theorem are errors.
lean() {
    printf '#!/bin/sh\n%s\n' "$1" >tools/lean
    chmod +x tools/lean
    mutations stated "$work/tools:$PATH"
}
lean 'echo "error: The prover found a counterexample"; exit 1'
[ "$status" = 0 ] && [ "$(cat packet)" = 'Rejected control' ] || { cat err >&2; fail 'accepted the disproved control'; }
for end in 'echo "error: The SAT solver timed out."; exit 1' 'echo counterexample; kill -s KILL $$' 'exit 0' 'exit 127'; do
    lean "$end"
    [ "$status" = 1 ] && [ ! -s packet ] || fail "counted a control after: $end"
done
printf '#!/bin/sh\nexit 0\n' >tools/leanchecker
chmod +x tools/leanchecker
rup=$MAKOTO_RUP_CHECK
MAKOTO_RUP_CHECK=$work/tools/leanchecker
lean 'cd "$MAKOTO_CORE_LRAT_DIR" && echo 1 >problem.cnf && echo 1 >refutation.lrat'
MAKOTO_RUP_CHECK=$rup
[ "$status" = 1 ] && [ ! -s packet ] && grep -Fqx 'accepted changed control' err ||
    { cat err >&2; fail 'counted an accepted control'; }
# The same refused control must not count when a tool fails after the
# unchanged image was read.
mkdir broken
printf '#!/bin/sh\n[ ! -s "%s/used" ] || exit 1\nexec "%s" "$@"\n' "$work" "$(command -v xxd)" >broken/xxd
printf '#!/bin/sh\necho yes >"%s/used"\ncat "%s/header" "%s/control"\n' "$work" "$work" "$work" >controls
chmod +x broken/xxd
mutations refused "$work/broken:$work/tools:$PATH"
[ -s used ] && [ "$status" = 1 ] && [ ! -s packet ] || fail 'counted a failed tool as a rejected control'
grep -q '^could not write ' err || { cat err >&2; fail 'other failure of the tool'; }

# The public controls name one image each. A missing file is an error.
mkdir stage replay
cp public.dylib replay/first.dylib
offset=$(jq '.[]|select(.[0]=="_makoto_13norito_string_7strings_encode")|.[1]' public.symbols)
printf '\037\040\003\325' | dd of=replay/first.dylib bs=1 seek="$offset" conv=notrunc 2>/dev/null
echo '{}' >stage/library.core.json
jq -cn '{controls:[["first",0,0,"admitted"],["second",0,0,"admitted"]],tasks:[],jobs:1}' >replay/request
status=0
MAKOTO_PUBLIC_PREFLIGHT=unused MAKOTO_ENCODER_PREFLIGHT=unused \
    sh "$native/encoder_frame.sh" --public-replay replay stage >packet 2>err || status=$?
[ "$status" = 1 ] && [ ! -e replay/observations ] && grep -q '^could not copy replay/second.dylib$' err ||
    { cat err >&2; fail 'counted a missing image as a rejected control'; }
echo "Matched $total frame goals, $accepted changed goals and $refused refusals. Rejected $malformed malformed requests."
