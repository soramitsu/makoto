#!/bin/sh
# Check linked diagnostic windows against proved Core statements. The
# supplied Ofuda must already have passed independent source verification.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(dirname "$here")
usage() { echo "usage: $0 --image FILE --core FILE --ofuda FILE --out DIR"; }
bad() { usage >&2; exit 2; }
image='' core='' ofuda='' out=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --image|--core|--ofuda|--out)
            [ "$#" -ge 2 ] || bad
            key=$1; value=$2; shift 2 ;;
        --image=*|--core=*|--ofuda=*|--out=*) key=${1%%=*}; value=${1#*=}; shift ;;
        *) bad ;;
    esac
    [ -n "$value" ] || bad
    case "$key" in
        --image) image=$value ;;
        --core) core=$value ;;
        --ofuda) ofuda=$value ;;
        --out) out=$value ;;
    esac
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$ofuda" ] && [ -n "$out" ] || bad
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd -P)
work=$(mktemp -d "$out/.checking-XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -- "$image" "$work/image.bin"
cp -- "$core" "$work/core"
cp -- "$ofuda" "$work/ofuda"
build() {
    mkdir "$work/$1"
    cp -R "$native/$1/Kamotsu.toml" "$native/$1/src" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    printf '%s\n' "$work/$1/target/debug/$1"
}
templates() {
    for file in "$1"/templates/*.lean.in; do
        jq -Rs --arg key "$(basename "$file" .lean.in)" '{($key):.}' "$file"
    done | jq -sc 'add'
}
rules() (
    cd "$native"
    printf '%s\n' faults/verify.sh faults/*.lean \
        diagnostics/windows.json diagnostics/templates/*.lean.in \
        fault_guards/*.json fault_guards/templates/*.lean.in \
        fault_blocks/rotations.json fault_blocks/templates/*.lean.in >"$work/files"
    for name in image length_read diagnostics fault_guards fault_blocks; do
        printf '%s\n' "$name/Kamotsu.toml" "$name"/src/*.mkt >>"$work/files"
    done
    "$blocks" rules "$work/files"
)
export LC_ALL=C
blocks=${MAKOTO_FAULT_BLOCKS:-$(build fault_blocks)}
rules >"$work/rules"
reader=${MAKOTO_IMAGE_READER:-$(build image)}
guard=${MAKOTO_FAULT_GUARDS:-$(build fault_guards)}
length=${MAKOTO_LENGTH_READ:-$(build length_read)}
windows=${MAKOTO_DIAGNOSTICS:-$(build diagnostics)}
profile=$native/fault_guards
plan=$native/fault_blocks
cd "$work"
"$reader" index image.bin >layout
"$reader" linkage image.bin >linkage.json
"$reader" ranges image.bin core >ranges.json
"$guard" shapes core >shapes.json
"$blocks" observe core ofuda image.bin layout linkage.json ranges.json shapes.json >observations
if ! "$length" --decode prefix >actions; then
    echo 'changed checked collection prefix reader' >&2
    exit 1
fi
"$blocks" actions observations actions >fields
"$blocks" rotations core fields raw "$plan/rotations.json" "$plan/templates/rotate.lean.in" >rotations.json
templates "$profile" >guard-templates
templates "$native/diagnostics" >window-templates
"$guard" selection core fields raw "$profile/selection.json" guard-templates >selection.json
"$guard" entries core fields raw image.bin layout "$profile/entries.json" guard-templates >entries.json
"$windows" "$native/diagnostics/windows.json" fields raw window-templates >windows.json
"$guard" local core fields raw "$profile/local.json" incoming guard-templates >operands
"$guard" live core fields raw "$profile/live.json" incoming "$profile/entries.json" >live.json
{
    printf '['
    cat rotations.json
    for part in selection.json entries.json windows.json operands live.json; do printf ','; cat "$part"; done
    printf ']'
} >groups
cat "$plan/templates/imports.lean.in" blocks.lean "$plan/templates/traces.lean.in" >first.lean
mkdir proof
"$blocks" assemble observations groups first.lean "$plan/templates/axioms.lean.in" proof/Candidate.lean >coverage
(
    cd "$native/../lean"
    export LEAN_PATH="$work/proof"
    for mod in Diagnostics Decisions FieldWindows ArrayGuards UtfPath ScalarWindows \
        FormatFaults IteratorWindows OpenWindows CrcWindow SpanReadFaults PrefixWriteFaults \
        SpanWriteFaults HeaderWriteFaults FrameCopyFaults UtfEntryFaults LiteralParseFault WordWindows Candidate
    do
        if [ "$mod" != Candidate ]; then cp "$here/$mod.lean" "$LEAN_PATH/"; fi
        lean -j1 -DwarningAsError=true -R "$LEAN_PATH" -o "$LEAN_PATH/$mod.olean" "$LEAN_PATH/$mod.lean"
        leanchecker "$mod"
    done
)
rules >after
cmp rules after
archive=proofs-${work##*.checking-}
"$blocks" receipt coverage image.bin ofuda rules "$archive" >proof/diagnostics.json
cp proof/diagnostics.json result
[ ! -e "$out/$archive" ] && [ ! -L "$out/$archive" ] && [ ! -d "$out/diagnostics.json" ] || exit 1
mv proof "$out/$archive"
mv -f result "$out/diagnostics.json"
jq -r '"Checked \(.write_exit_pairs) write/exit blocks for \(.distinct_faults) source faults"' "$out/$archive/diagnostics.json"
