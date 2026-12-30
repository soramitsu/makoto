#!/bin/sh
# usage: relocated.sh Z3 TOOLS ENGINE SAIL IMAGE PROOF OUTPUT LEAN_BIN
#        [--cadical FILE] [--mutations]
# Follow the handler of the linked image through the shared counter, and
# compile the Lean proof that a slide of the image keeps every site. ENGINE
# is the output of pcode_effects/engine.sh and SAIL the pinned
# instrs64.sail. PROOF holds the certificate of the counter. --cadical
# writes it to the new directory PROOF and checks it. OUTPUT is a new
# directory for the Lean modules. PATH_CONTROLS, PATH_ENTER,
# MAKOTO_RUP_CHECK and MAKOTO_STREAM_RUP name the built programs of
# path_evidence.sh. The report goes to standard output.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: relocated.sh Z3 TOOLS ENGINE SAIL IMAGE PROOF OUTPUT LEAN_BIN [--cadical FILE] [--mutations]' >&2
    exit 2
}
[ "$#" -ge 8 ] || usage
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
engine=$(CDPATH='' cd -- "$3" && pwd)
sail=$4 image=$5 proof=$6 output=$7
lean=$(CDPATH='' cd -- "$8" && pwd)
shift 8
cadical='' mutations=no
while [ "$#" -gt 0 ]; do
    case $1 in
        --cadical) [ "$#" -ge 2 ] || usage; cadical=$(command -v "$2"); shift 2 ;;
        --mutations) mutations=yes; shift ;;
        *) usage ;;
    esac
done
: "${PATH_CONTROLS:?set PATH_CONTROLS to the built path_controls}"
export PATH_CONTROLS
. "$here/observe.sh"
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
proof=$(absolute "$proof") output=$(absolute "$output")
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-relocated.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cat "$image" >"$dir/image"
cat "$sail" >"$dir/instrs64.sail"
cd "$dir"
bodies image
"$tools/image_fields" verify image >integrity.json
edits=none
if [ "$mutations" = yes ]; then edits=audit; fi
sh "$here/handler.sh" "$z3" "$tools" image "$edits" >handler.json

# Every site of the six regions, for the module that Lean checks.
"$tools/relocation" plan >plan.json
session runtime_observer decoded decoded.json image plan.json
accepted decoded.json
"$tools/relocation" table image decoded.json "$here/../relocation/RelocatedTable.lean.in" >RelocatedTable.lean

# Sail decodes the twenty words of the counter. SLEIGH executes them.
jq -c --slurpfile names "$here/../sail_masks/spellings.json" \
    '{scope: "counter", words: [.counter[] | .[1:3]], spellings: ($names[0] + {"525": "ldadd", "90": "blr"})}' \
    decoded.json >words.json
"$tools/sail_masks" decode instrs64.sail words.json >sail.json
"$tools/relocation" fields sail.json >masks.json
"$tools/runtime_observer" words image plan.json >words
"$engine/translate" "$engine/AARCH64.sla" <words >pcode
session runtime_observer extension extension.json image plan.json pcode
jq -c '.graph[:1]' extension.json >graph.json
"$tools/symbolic_circuit" expression sleigh graph.json >problem.cnf
if [ -n "$cadical" ]; then
    sh "$here/../path_evidence.sh" --problem problem.cnf --produce "$proof" \
        --cadical "$cadical" --timeout 600 >receipt.json
else
    sh "$here/../path_evidence.sh" --problem problem.cnf --replay "$proof" >receipt.json
fi
echo '[true,[]]' >request.json
addresses request.json layout-report.json
if [ "$mutations" = yes ]; then
    jq -c .rejected extension.json >counter.json
    "$tools/relocation" controls counter.json >rejected.json
else
    echo '{}' >rejected.json
fi
jq -c --arg image "$(digest image)" --arg sail "$(digest instrs64.sail)" --arg sla "$(digest "$engine/AARCH64.sla")" \
    --slurpfile integrity integrity.json --slurpfile handler handler.json --slurpfile layout layout-report.json \
    --slurpfile masks masks.json --slurpfile receipt receipt.json --slurpfile rejected rejected.json \
    '{image_sha256: $image, verified_image: $integrity[0].image_sha256, handler: $handler[0],
      layout: $layout[0], sail: $sail, sla: $sla, first_masks: $masks[0], pending: .pending,
      costs: .costs, certificate: $receipt[0], rejected: $rejected[0]}' extension.json >observations.json
"$tools/relocation" report image observations.json >result.json

# The generated modules replace LinkedMachImage and RelocatedTable. The
# handler reader checks the import order and the site table.
mkdir "$output"
"$tools/projection" image-source image >LinkedMachImage.lean
jq -r '["LinkedMach", "LinkedMachImage"] + (.prints | keys_unsorted) |
    reduce .[] as $name ([]; if index($name) then . else . + [$name] end) | .[]' plan.json >names
: >modules
set --
while read -r name; do
    case $name in
        LinkedMachImage|RelocatedTable) ;;
        *)
            cat "$here/../$name.lean" >"$name.lean"
            printed=$(jq --arg name "$name" '.prints | has($name)' plan.json)
            if [ "$printed" != false ]; then set -- "$@" "$name.lean" "$here/../$name.lean"; fi ;;
    esac
    jq -cn --arg name "$name" --rawfile text "$name.lean" '{($name): $text}' >>modules
done <names
jq -cjs 'add' modules >sources
jq -Rn '[inputs | [., true]]' names >inventory.json
"$tools/handler_checks" inventory inventory.json "$@" >/dev/null
"$tools/image_fields" source LinkedMachImage.lean image closure adapter batch >/dev/null
"$tools/handler_checks" table image RelocatedTable.lean >/dev/null
jq -cj .prints plan.json >prints
sh "$here/../projection/compile.sh" "$dir" "$output" "$lean" "$tools/projection" "$tools/lean_schedule" >compiled.json
jq -S --rawfile version version --slurpfile modules compiled.json \
    '. + {lean: ($version | rtrimstr("\n")), modules: $modules[0]}' result.json
finished=yes
