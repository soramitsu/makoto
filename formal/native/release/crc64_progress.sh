#!/bin/sh
# Replay the linked CRC proof and every termination module. The native
# checker derives both the loop ranks and the archive manifest.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() { echo 'usage: crc64_progress.sh --image IMAGE (--core CORE | --timed) --out DIR [--replay FILE]'; }
bad() { usage >&2; exit 2; }
image='' core='' destination='' previous='' timed=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --timed) timed=yes ;;
        --image|--core|--out|--replay)
            [ "$#" -ge 2 ] || bad
            case "$1" in
                --image) image=$2 ;;
                --core) core=$2 ;;
                --out) destination=$2 ;;
                --replay) previous=$2 ;;
            esac
            shift ;;
        --image=*) image=${1#*=} ;;
        --core=*) core=${1#*=} ;;
        --out=*) destination=${1#*=} ;;
        --replay=*) previous=${1#*=} ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$destination" ] || bad
if [ "$timed" = yes ]; then
    [ -z "$core" ] || bad
    symbol=_mk_crc64_update
else
    [ -n "$core" ] || bad
    symbol=_mk_crc64_xz_copy
fi
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/crc64-progress.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/crc64_machine/linked.sh
. "$native/crc64_machine/linked.sh"
observation=observe mode=prove
crc64_collect
crc64_verify
rank=${MAKOTO_CRC_RANK:-$(literal_build release/crc_rank)}
literal_result "$work/scan" "$rank" scan "$work/code"
jq -cjs '.[0]+{loops:.[1].loops}' "$work/meta" "$work/scan" > "$work/loops"
literal_result "$work/trace" "$machine" progress "$work/code" "$work/table" "$work/loops" "$work/seed"
if [ -n "$core" ]; then
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    cp "$core" "$work/core"
    literal_result "$work/ranges" "$reader" ranges "$work/image" "$work/core"
    literal_result "$work/selection" "$tables" select "$work/core" "$native/crc64_machine/wrapper.json" \
        "$work/ranges" "$work/image"
else
    : > "$work/core"
    : > "$work/selection"
fi
set --
kind=linked model=RankBase
if [ -n "$previous" ]; then
    set -- "$previous" "$(dirname "$previous")"
    if jq -e 'has("rank_chunks") | not' "$previous" >/dev/null; then
        kind=linked-legacy model=Legacy
    fi
fi
cat "$release/crc64_progress.lean.inc" "$release/crc_rank/$model.lean.inc" > "$work/template"
literal_result "$work/packet" "$rank" "$kind" "$work/code" "$work/report" "$work/template" "$work/selection" \
    "$work/image" "$work/core" "$work/trace"
jq -cej '.report' "$work/packet" > "$work/fresh"
stage=$work/proof
mkdir "$stage"
cp "$native/Flow.lean" "$release/CrcSpan.lean" "$stage/"
compile_module() (
    cd "$formal"
    export LEAN_PATH="$stage"
    log=$stage/$1-axioms.log
    lean -j1 -DwarningAsError=true -R "$stage" -o "$stage/$1.olean" "$stage/$1.lean" \
        > "$log" || { cat "$log" >&2; exit 1; }
    if grep -E 'sorryAx|Lean\.ofReduceBool' "$log" >&2; then
        echo "unexpected axiom in $1" >&2
        exit 1
    fi
    if [ "$2" = plain ]; then cat "$log"; rm "$log"; fi
    leanchecker "$1"
)
compile_module Flow plain
compile_module CrcSpan plain
if [ "$kind" = linked-legacy ]; then
    jq -ej '.base' "$work/packet" > "$stage/Crc64Progress.lean"
    compile_module Crc64Progress plain
else
    jq -ej '.base' "$work/packet" > "$stage/RankBase.lean"
    compile_module RankBase audit
    jq -er '.blocks[][0]' "$work/packet" > "$work/labels"
    # Check pairs of independent blocks and observe both exit codes.
    pid=''
    while read -r first; do
        jq -ej --argjson i "$first" '.blocks[] | select(.[0]==$i) | .[2]' "$work/packet" \
            > "$stage/RankBlock$first.lean"
        compile_module "RankBlock$first" audit </dev/null &
        other=$!
        if [ -z "$pid" ]; then
            pid=$other
        else
            failed=no
            wait "$pid" || failed=yes
            wait "$other" || failed=yes
            [ "$failed" = no ] || exit 1
            pid=''
        fi
    done < "$work/labels"
    if [ -n "$pid" ]; then wait "$pid"; fi
    jq -ej '.source' "$work/packet" > "$stage/Crc64Progress.lean"
    compile_module Crc64Progress audit
fi
literal_result "$work/progress.json" "$rank" archive "$work/fresh" "$stage" "$@" || {
    echo 'stale CRC64 progress evidence' >&2
    exit 1
}
mkdir -p "$destination"
cp -R "$stage/." "$destination/"
mv "$work/progress.json" "$destination/progress.json"
printf 'Proved CRC64 loop and caller progress: %s\n' "$(jq '.loop_sites | length' "$work/fresh")"
finished=yes
