#!/bin/sh
# Reports from the previous Python driver over a purpose-built instruction
# sequence with the same two region lengths and all supported clause types.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
build() {
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/../$1" "$dir/$1" >&2 || return 1
    echo "$dir/$1"
}
if [ "$#" = 0 ]; then
    bin=$(build vector_operands)
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
reject() {
    expected=$1
    shift
    if "$bin" "$@" >rejected 2>err; then echo "accepted $1" >&2; exit 1; fi
    test ! -s rejected
    test "$(cat err)" = "$expected"
}
if [ -n "${INSTRS64:-}" ]; then
    masks=${SAIL_MASKS:-$(build sail_masks)}
    effects=${SAIL_TRIALS:-$(build sail_trials)}
fi
cd "$dir"
for kind in chain slices; do
    case $kind in
        chain) changes=1 sha=11d03e10545f87379ea3703430189fbc52c12f388668f0ff1684f53894e736b7 ;;
        slices) changes=0 sha=c29c6a7d1b7dd4ab76e9556a7277344da60e42d572a00657eb9e066d5657333f ;;
    esac
    for file in "$kind" "$kind.sail" "$kind.observations"; do
        gzip -dc "$here/fixtures/$file.gz" >"$file"
    done
    "$bin" plan "$kind" "$changes" >"$kind.plan"
    test "$(shasum -a 256 "$kind.plan" | cut -c1-64)" = "$sha"
    "$bin" audit "$kind" "$changes" "$kind" "$kind" "$kind.observations" "$kind.sail" >report
    cmp "$here/fixtures/$kind.json" report
done
reject 'wrong Sail revision' snapshot chain
ln -s chain link
reject 'invalid Sail decoder' snapshot link
head -c 7811 chain >short
reject '' plan short 1
reject '' plan chain 2
reject '' audit chain 0 chain chain chain.observations chain.sail
reject '' audit chain 1 slices chain chain.observations chain.sail
reject '' audit chain 1 chain chain slices.observations chain.sail
reject '' audit chain 1 chain chain chain.observations slices.sail

# The first row is SUB SP, SP, #448. Consume all named fields exactly
# once and compare them with the unmodified Capstone detail.
clause() {
    jq -c "$1" chain.sail >changed
    reject "$2" audit chain 1 chain chain chain.observations changed
}
clause 'del(.[0][1].imm12)' ''
clause '.[0][1].extra=0' ''
clause '.[0][1].S=1' ''
clause '.[0][1].imm12=4096' ''
clause '.[0][1].imm12=449' 'operand mismatch at 0x1000449d0'
clause '.[1949]=.[0]' 'accepted operand mutation'
clause '.[1949][0]=[18] | .[1949][1].op=0' 'changed Sail family'
for edit in '.observations[0][0]+=4' '.observations[0][1]+=1' '.words[0][0]+=1' \
            '.observations[0][3][0][1]=1' '.observations[0][3][1][2]=1' \
            '.observations[0][3][2][6]=0' '.observations[37][8]=null' \
            '.observations[37][7]=false' '.observations[290][3][1][4]=0'; do
    jq -c "$edit" chain.observations >changed
    reject '' audit chain 1 chain chain changed chain.sail
done
jq -c '.observations[37][8]=2' chain.observations >changed
reject 'operand mismatch at 0x100044a64' audit chain 1 chain chain changed chain.sail
# Both decoders agree on an interior destination. The callee check must
# still refuse it, even before considering the explicit negative controls.
jq -c '.[411][1].imm26+=1' chain.sail >changed
jq -c '.observations[411][3][0][0]+=4' chain.observations >edited
reject 'wrong scalar call destination' audit chain 1 chain chain edited changed
echo 'Compared 1,949 instructions per layout, 68 Sail forms and 20 changed-word checks.'

if [ -n "${INSTRS64:-}" ]; then
    "$bin" snapshot "$INSTRS64" >source
    for kind in chain slices; do
        "$effects" operands "$kind.plan" >live
        cmp "$kind.observations" live
        "$masks" decode source live >selected
        cmp "$kind.sail" selected
    done
    echo 'Reproduced both observations with the Makoto decoder and the pinned Arm decoder.'
fi
finished=yes
