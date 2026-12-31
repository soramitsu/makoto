#!/bin/sh
# The pinned source and C model feed separate Makoto projections. The
# controls exercise the live readers before checking their verdicts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: MAKOTO_TEST_SAIL_SOURCE=FILE MAKOTO_TEST_SAIL_SNAPSHOT=FILE sh sail_correspondence.sh --controls'
    echo '       sh sail_correspondence.sh --proof-inputs|--inputs SAIL SNAPSHOT SITES'
}
invalid() { usage >&2; exit 2; }
case ${1-} in
    -h|--help) usage; exit 0 ;;
    --controls)
        test "$#" = 1 || invalid
        sail=${MAKOTO_TEST_SAIL_SOURCE:-}
        snapshot=${MAKOTO_TEST_SAIL_SNAPSHOT:-}
        test -n "$sail" && test -n "$snapshot" || invalid
        mode=controls ;;
    --proof-inputs|--inputs)
        test "$#" = 4 || invalid
        sail=$2 snapshot=$3 sites=$4 mode=inputs
        if test "$1" = --proof-inputs; then mode=proof; fi ;;
    *) invalid ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
SAIL_ARGUMENTS=${SAIL_ARGUMENTS:-$(tool sail_arguments)}
DECODER_CONTROLS=${DECODER_CONTROLS:-$(tool decoder_controls)}
export SAIL_ARGUMENTS DECODER_CONTROLS
"$SAIL_ARGUMENTS" decoder "$sail" >"$work/instrs64.sail"
if test "$mode" != controls; then
    "$SAIL_ARGUMENTS" base "$(dirname "$sail")/v8_base.sail" >/dev/null
fi
snap=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
"$snap" snapshot "$snapshot" "$work"
gzip -dc "$work/armv9.c.gz" >"$work/model"
"$snap" model "$work/model" "$work"
sh "$here/sail_arguments/project.sh" "$work"
if test "$mode" != controls; then
    "$SAIL_ARGUMENTS" "$mode" "$here" "$work" "$sites"
    exit 0
fi
for group in Reserved DataProcImm BranchExcSys LoadStore DataProcReg DataProcFPSIMD; do
    "$DECODER_CONTROLS" ordered "$group" "$work/$group.pair" >>"$work/ordered"
    echo >>"$work/ordered"
done
"$SAIL_ARGUMENTS" context "$work/BranchExcSys.c" >"$work/context"
"$DECODER_CONTROLS" edits "$work/context" >"$work/changes"
"$SAIL_ARGUMENTS" observe "$work" "$work/changes" >"$work/results"
"$DECODER_CONTROLS" controls "$work/context" "$work/results"
