#!/bin/sh
# Compare core_observe.sh with observations recorded from the Python
# interpreters it replaces. fixture/image.gz holds twelve routines of the
# linked Norito library at new addresses and fixture/core.json.gz their
# Core functions without source spans. fixture/expected lists a digest of
# each report with sorted keys, or the reason for a refusal. This check
# does not run Lean. verify.sh does.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/core-observer.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
MAKOTO_SLOT_STACK=${MAKOTO_SLOT_STACK:-$(literal_build release/slot_stack)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_OBSERVER MAKOTO_SLOT_STACK
cd "$work"
gzip -dc "$here/fixture/image.gz" >image
gzip -dc "$here/fixture/core.json.gz" >core
"$MAKOTO_IMAGE_READER" ranges image core >ranges
observe() { sh "$native/core_observe.sh" "$@"; }
block() { "$MAKOTO_CORE_OBSERVER" block "$1"; }
fail() { echo "$1" >&2; exit 1; }
tab=$(printf '\t')
: >seen
# digest FILE: ignore key order and the order of the store events.
digest() {
    jq -cS 'walk(if type=="object" and has("events") then .events|=sort else . end)' "$1" >sorted
    shasum -a 256 <sorted | cut -d' ' -f1
}
# record LABEL FILE...: digests of complete reports
record() {
    label=$1
    shift
    : >digests
    for report in "$@"; do digest "$report" >>digests; done
    printf '%s\t' "$label" >>seen
    paste -sd' ' digests >>seen
}
# check LABEL COMMAND...: one report on standard output, or a refusal
check() {
    label=$1 status=0
    shift
    "$@" >out 2>err || status=$?
    case $status in
        0) record "$label" out ;;
        1) [ ! -s out ] || fail "partial report for $label"
           printf '%s\trefused: %s\n' "$label" "$(reason)" >>seen ;;
        *) cat err >&2; fail "$label ended with status $status" ;;
    esac
}
reason() { head -n 1 err; }
# malformed COMMAND...: no terms exist, so there is no reason to compare
malformed() {
    status=0
    "$@" >out 2>err || status=$?
    [ "$status" = 1 ] && [ ! -s out ] && [ -s err ] || fail "accepted malformed input: $*"
}
# change ID INDEX MASK FILE: flip bits of one instruction in the image
change() {
    offset=$(jq --argjson id "$1" --argjson i "$2" '[.[]|select(.[0]==$id and $i*4<.[3])][0][2]+4*$i' ranges)
    word=$(od -An -v -t u4 -j "$offset" -N 4 image | tr -d ' ')
    word=$((word ^ $3))
    cp image "$4"
    # shellcheck disable=SC2059
    printf "$(printf '\\%03o\\%03o\\%03o\\%03o' $((word&255)) $((word>>8&255)) $((word>>16&255)) $((word>>24&255)))" |
        dd of="$4" bs=1 seek="$offset" conv=notrunc 2>/dev/null
}
# code ID FILE: the instructions of one routine
code() {
    jq -r --argjson id "$1" '.[]|select(.[0]==$id)|"\(.[2]) \(.[3])"' ranges | {
        read -r start size
        head -c "$((start+size))" "$2" | tail -c "$size"
    }
}

echo '[11,31,32,44,66,75,94,96,101,127,128,130]' >ids
check terms observe terms image core ids
echo '[200]' >absent
malformed observe terms image core absent
echo '[[31,0,0],[66,0,0],[127,0,0],[128,0,0]]' >selection
check primitive observe frame primitive image core selection
echo '[[11,0,0]]' >partial
check primitive-partial observe frame primitive image core partial
check header-store observe frame header-store image core
check frame-store observe frame frame-store image core
jq -c '.fns[75].name.name="other"' core >renamed
malformed observe frame frame-store image renamed
code 75 image >word
check word observe frame word image core word
head -c 260 word >short
check word-short observe frame word image core short
check block block core
jq -c '.fns[32].name.name="other"' core >renamed
malformed block renamed

# Changed instructions and Core functions
while read -r id index mask; do
    change "$id" "$index" "$mask" changed
    echo "[$id]" >one
    check "terms-$id-$index-$mask" observe terms changed core one
    check "scalar-$id-$index-$mask" observe code scalar core image changed "$id"
    check "progress-$id-$index-$mask" observe code progress core image changed "$id"
    if [ "$id" = 66 ] || [ "$id" = 128 ]; then
        check "frame-$id-$index-$mask" observe code frame core image changed "$id"
    fi
    if [ "$id" = 75 ]; then
        code 75 changed >word
        check "word-$id-$index-$mask" observe frame word image core word
    fi
done <"$here/fixture/changes"
while IFS=$tab read -r label edit; do
    jq -c "$edit" core >edited
    check "edit-$label" observe terms image edited ids
    check "block-$label" block edited
done <"$here/fixture/edits"

# The path observers read the file ranges from a plan.
jq -c --slurpfile core core '[.[]|[($core[0].fns[.[0]].name|.module+"::"+.name),
    .[0],.[1],.[2],.[2]+.[3]]]' ranges >plan
mkdir progress stores
observe scalars progress image core plan progress
record progress progress/*
change 101 4 0x400 changed
code 101 changed >stores/101.changed
observe scalars stores image core plan stores
rm stores/101.changed
record stores stores/*

# The initializer of the encoder, with changed instructions
mkdir -p start/inputs
cp image core start/inputs/
echo '[44,66,{}]' >start/ids
code 44 image >start/code
code 66 image >start/child
od -An -v -t u1 start/code | jq -cs '. as $code|[["same",$code],["limit",($code|.[12]=44)]]' >start/cases
observe initializer start
record initializer start/initializer-0 start/initializer-1 start/initializer-2
od -An -v -t u1 start/code | jq -cs '. as $code|[["partial",($code|.[56]=.[56]+1)]]' >start/cases
check initializer-partial observe initializer start
echo x >>start/child
check initializer-ranges observe initializer start

if [ -n "${CORE_OBSERVER_RECORD:-}" ]; then
    cp seen "$CORE_OBSERVER_RECORD"
else
    diff "$here/fixture/expected" seen || fail 'an observation differs from the recorded one'
    # The comparison itself has to notice a changed digest.
    sed '1s/[0-9]/x/' seen >wrong
    if cmp -s "$here/fixture/expected" wrong; then fail 'accepted a changed digest'; fi
fi
for call in 'terms image core' 'frame word image core' 'code scalar core image image' 'other image core ids'; do
    status=0
    # shellcheck disable=SC2086
    sh "$native/core_observe.sh" $call >out 2>err || status=$?
    [ "$status" = 2 ] && [ ! -s out ] || fail "accepted $call"
done

# The verifier has to stop at the first program that does not build, with
# either shell, before it looks for the program.
printf '#!/bin/sh\necho "no build" >&2\nexit 1\n' >broken
chmod +x broken
for shell in sh bash; do
    for name in MAKOTO_IMAGE_READER MAKOTO_CORE_OBSERVER MAKOTO_CORE_EQUIVALENCE MAKOTO_RUP_CHECK; do
        status=0
        (
            export KAMOTSU="$work/broken" MAKOTO_CORE_EQUIVALENCE=false MAKOTO_RUP_CHECK=false
            unset "$name"
            exec "$shell" "$native/core_verify.sh" --core core --object image --output unbuilt
        ) >out 2>err || status=$?
        [ "$status" = 1 ] && [ ! -s out ] && [ "$(cat err)" = 'no build' ] && [ -z "$(ls -A unbuilt)" ] ||
            { cat err >&2; fail "$shell core_verify.sh went on without $name (status $status)"; }
    done
done

# A program that prints nothing has failed, although its status is 0.
printf '#!/bin/sh\n' >silent
cat >partial <<TOOL
#!/bin/sh
case \$1 in frame-word) exit 0 ;; esac
exec "$MAKOTO_CORE_OBSERVER" "\$@"
TOOL
cat >control <<'TOOL'
#!/bin/sh
case $1 in plan) echo '{"copy":"a moved copy"}' ;; destination) cat "$2" ;; esac
TOOL
chmod +x silent partial control
code 75 image >word
# silenced NAME PROGRAM REASON COMMAND...
silenced() {
    name=$1 program=$2 text=$3 status=0
    shift 3
    (export "$name=$work/$program"; exec "$@") >out 2>err || status=$?
    [ "$status" = 1 ] && [ ! -s out ] && [ "$(head -n 1 err)" = "$text" ] ||
        { cat err >&2; fail "accepted an empty report in $*"; }
}
for shell in sh bash; do
    observer=$native/core_observe.sh
    silenced MAKOTO_CORE_OBSERVER silent 'empty observation' "$shell" "$observer" terms image core ids
    silenced MAKOTO_CORE_OBSERVER partial 'empty observation' "$shell" "$observer" frame word image core word
    silenced MAKOTO_SLOT_STACK silent 'empty observation' "$shell" "$observer" scalars stores image core plan stores
    silenced MAKOTO_UTF8_PATHS silent 'empty UTF-8 lane proof' env MAKOTO_RUP_CHECK=false "$shell" "$native/utf8_core.sh" core
    # The verdict about a refused copy has to be printed.
    silenced MAKOTO_CORE_CONTROLS control 'empty checker result' env MAKOTO_COPY_LOOP="$work/broken" \
        MAKOTO_CORE_EQUIVALENCE=false MAKOTO_RUP_CHECK=false "$shell" "$native/core_mutations.sh" \
        --core core --object image --proof-only
done
echo "Matched $(grep -vc 'refused: ' seen) reports and $(grep -c 'refused: ' seen) refusals."
finished=yes
