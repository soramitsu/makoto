#!/bin/sh
# Bind both public header declarations, their linked code, and the exact
# source verifier log before elaborating the wire and source theorems.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: header_contract.sh [--stage] IMAGE CORE ARTIFACT OFUDA DEFINITIONS SOURCE_REPLAY OUT'
}
case "${1:-}" in -h|--help) usage; exit 0 ;; esac
staged=no
if [ "${1:-}" = --stage ]; then staged=yes; shift; fi
[ "$#" = 7 ] || { usage >&2; exit 2; }
image=$1 core=$2 artifact=$3 ofuda=$4 definitions=$5 replay=$6
mkdir -p "$7"
out=$(CDPATH='' cd "$7" && pwd -P)
work=$(mktemp -d "$out/.checking.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
stage=$work/proofs
if [ "$staged" = yes ]; then stage=$out; fi
mkdir -p "$stage"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
MAKOTO_HEADER_RECEIPTS=${MAKOTO_HEADER_RECEIPTS:-$(literal_build release/header_receipts)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_FRAME_TRACE MAKOTO_HEADER_RECEIPTS
receipts=$MAKOTO_HEADER_RECEIPTS
revision=${MAKOTO_REVISION:-$(literal_build release/revision)}

# Repeat all bindings from the caller's files after replay. The signed
# source is compared against the actual artifact, including its final LF.
bind_inputs() (
    dst=$1
    mkdir -p "$dst"
    cp "$image" "$dst/image"
    cp "$core" "$dst/core"
    cp "$artifact" "$dst/artifact"
    cp "$ofuda" "$dst/ofuda"
    cp "$definitions" "$dst/definitions"
    cp "$replay" "$dst/replay"
    "$MAKOTO_IMAGE_READER" ranges "$dst/image" "$dst/core" > "$dst/ranges"
    "$MAKOTO_CORE_TABLES" select "$dst/core" "$native/frame_trace/bounded.json" \
        "$dst/ranges" "$dst/image" > "$dst/selection"
    "$receipts" identity "$dst/image" "$dst/core" "$dst/artifact" "$dst/ofuda" \
        "$dst/definitions" "$dst/selection" > "$dst/identity"
    echo '[]' > "$dst/links"
    "$MAKOTO_FRAME_TRACE" inspect_header_bounded "$dst/selection" "$dst/links" bounded > /dev/null
    "$MAKOTO_CORE_TABLES" source "$dst/core" "$dst/artifact" "$dst/ofuda" "$dst/replay" > "$dst/source"
    "$MAKOTO_CORE_TABLES" compare "$dst/core" "$dst/artifact" > "$dst/transfer"
    "$MAKOTO_IMAGE_READER" linked "$dst/image" "$dst/core" "$dst/image" "$dst/artifact" > "$dst/mapped"
    "$revision" binding "$dst/source" "$dst/mapped" "$dst/transfer" > "$dst/signed"
)

# Check each generated object and its axiom audit independently.
compile_module() (
    module=$1
    log=$stage/$module-axioms.log
    cd "$formal"
    lean -j1 -DwarningAsError=true -R "$stage" -o "$stage/$module.olean" "$stage/$module.lean" > "$log" ||
        { cat "$log" >&2; exit 1; }
    if grep -E 'sorryAx|Lean.ofReduceBool' "$log" >&2; then
        echo 'unexpected native/sorry axiom' >&2
        exit 1
    fi
    leanchecker "$module"
)

input=$work/before
bind_inputs "$input"
signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
MAKOTO_TERM_PROJECTION=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
export MAKOTO_TERM_PROJECTION
sh "$release/control_bounds.sh" --image "$input/image" --core "$input/core" --out "$stage/bounds" > /dev/null
sh "$release/link_slot_memory_header.sh" "$input/image" "$input/core" "$stage/header" --streaming "$stage/bounds" > /dev/null

support=$formal/.lake/build/lib/lean
export LEAN_PATH="$stage:$support"
cp "$release/header_wire.lean.inc" "$stage/HeaderWire.lean"
compile_module HeaderWire
sh "$release/term_projection/linked.sh" "$input/image" "$input/core" header-observed > "$work/packet"
head -n 1 "$work/packet" > "$work/paths"
tail -c "+$((1+$(wc -c < "$work/paths")))" "$work/packet" > "$stage/HeaderObserved.lean"
(
    cd "$formal"
    MAKOTO_CORE_CADICAL=$(lake env which cadical)
    export MAKOTO_CORE_CADICAL MAKOTO_CORE_LRAT_DIR="$stage"
    unset MAKOTO_CORE_REPLAY_DIR
    lean "-Dsat.solver=$native/core_lrat.sh" -DwarningAsError=true -R "$stage" \
        -o "$stage/HeaderObserved.olean" "$stage/HeaderObserved.lean"
    leanchecker HeaderObserved
)
literal_rup "$stage"

export LEAN_PATH="$stage:$stage/header:$stage/bounds:$support"
mkdir -p "$stage/MakotoPkg"
cp "$input/definitions" "$stage/MakotoPkg/Defs.lean"
(
    cd "$formal"
    lean -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 -DwarningAsError=true \
        -R "$stage" -o "$stage/MakotoPkg/Defs.olean" "$stage/MakotoPkg/Defs.lean"
    leanchecker MakotoPkg.Defs
)
cp "$release/header_source.lean.inc" "$stage/HeaderSource.lean"
compile_module HeaderSource
"$signed" header-readers "$input/artifact" > "$stage/HeaderContracts.lean"
compile_module HeaderContracts
"$receipts" source-link "$input/selection" "$release/header_link.lean.inc" > "$stage/HeaderLink.lean"
compile_module HeaderLink

bind_inputs "$work/after"
for key in identity signed selection; do cmp "$input/$key" "$work/after/$key"; done
"$receipts" source-report "$input/identity" "$input/signed" "$input/selection" "$work/paths" \
    "$stage/header/streaming-header.json" "$stage/HeaderSource.lean" "$stage/HeaderContracts.lean" \
    "$stage/HeaderLink.lean" "$stage/HeaderObserved.lean" "$stage/problem.cnf" "$stage/refutation.lrat" > "$work/result"
mv "$work/result" "$stage/header-source.json"
if [ "$staged" = no ]; then
    dst=$(mktemp -d "$out/proofs-XXXXXXXX")
    rmdir "$dst"
    mv "$stage" "$dst"
    jq -S --arg proof_directory "${dst##*/}" '.+{$proof_directory}' "$dst/header-source.json" > "$work/public"
    mv "$work/public" "$out/header-source.json"
    echo 'Verified both public header results on all supported slice inputs.'
fi
