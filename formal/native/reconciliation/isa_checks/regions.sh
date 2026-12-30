#!/bin/sh
# usage: regions.sh Z3 TOOLS ENGINE SAIL IMAGE PROOF [--cadical FILE] [--mutations]
# Compare the effects of the 1,448 instructions in the linked image with
# SLEIGH p-code and with the pinned Sail decoder. ENGINE is the output of
# pcode_effects/engine.sh and SAIL the pinned instrs64.sail. PROOF holds
# one certificate for every 32 instructions. --cadical writes them to the
# new directory PROOF and checks them. PATH_CONTROLS, PATH_ENTER,
# MAKOTO_RUP_CHECK and MAKOTO_STREAM_RUP name the built programs of
# path_evidence.sh. The report goes to standard output.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: regions.sh Z3 TOOLS ENGINE SAIL IMAGE PROOF [--cadical FILE] [--mutations]' >&2
    exit 2
}
[ "$#" -ge 6 ] || usage
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
engine=$(CDPATH='' cd -- "$3" && pwd)
sail=$4 image=$5 proof=$6
shift 6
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
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-regions.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cat "$image" >"$dir/image"
cat "$sail" >"$dir/instrs64.sail"
(cd "$dir" && bodies image)
if [ -n "$cadical" ]; then mkdir "$proof"; fi
if [ ! -d "$proof" ] || [ -h "$proof" ]; then echo 'unexpected proof directory' >&2; exit 1; fi
proof=$(CDPATH='' cd -- "$proof" && pwd)
cd "$dir"

# The native decoder names all instructions. Sail must select a clause
# that allows this name, and EXT must move the bytes that Sail selects.
"$tools/relocation" plan >plan.json
session runtime_observer decoded decoded.json image plan.json
accepted decoded.json
jq -c '[.closure, .adapter, .batch, .thunk, .handler | .[]]' decoded.json >instructions.json
jq -c --slurpfile names "$here/../sail_masks/spellings.json" \
    '{scope: "base", words: map([.[1], .[2]]), spellings: $names[0]}' instructions.json >words.json
"$tools/sail_masks" decode instrs64.sail words.json >sail.json
jq -c '.observations[]' sail.json >observations
: >given
while read -r row; do
    printf '%s\n' "$row" | jq -c '.[1]' >fields.json
    "$tools/sail_masks" ext fields.json >lanes
    jq -c . lanes >>given
done <observations
jq -cs . given >given.json
jq -c --slurpfile code instructions.json 'def hex($n): if $n == 0 then ""
        else hex($n / 16 | floor) + ("0123456789abcdef" | .[$n % 16:$n % 16 + 1]) end;
    [.observations[] | ["ext", hex($code[0][.[0]][1]), (.[1] | .Q, .imm4, .Rd, .Rn, .Rm)]]' sail.json >lanes.json
session runtime_observer architecture lanes.out lanes.json given.json
if ! jq -se 'length == 1 and (.[0] | length == 16 and all(. == null))' lanes.out >/dev/null; then
    jq -r '.[] | strings' lanes.out >&2
    exit 1
fi

# The thunk and the handler use the effects of the runtime code.
jq -c '[("closure", "adapter", "batch", "thunk", "handler") as $name |
    [$name, ($name == "thunk" or $name == "handler"), [.[$name][][0]]]]' decoded.json >sites.json
if [ "$mutations" = yes ]; then "$tools/isa_checks" changes >edits.json; else echo '[]' >edits.json; fi
"$tools/pcode_checks" sites image sites.json edits.json >sites
"$engine/translate" "$engine/AARCH64.sla" <sites >pcode
session pcode_checks audit image sites.json edits.json pcode audit.json
if ! jq -e '([.regions[].words] | add) == 1448 and ([.regions[].ext] | add) == 16' audit.json >/dev/null; then
    echo 'incomplete translation' >&2
    exit 1
fi

# One formula for each group is satisfiable if any instruction differs.
jq -r '.graphs | keys_unsorted[]' audit.json >labels
test "$(wc -l <labels)" -eq 47
: >receipts
while read -r label; do
    jq -c --arg label "$label" '.graphs[$label][:1]' audit.json >graph.json
    "$tools/symbolic_circuit" expression sleigh graph.json >problem.cnf
    if [ -n "$cadical" ]; then
        sh "$here/../path_evidence.sh" --problem problem.cnf --produce "$proof/$label" \
            --cadical "$cadical" --timeout 600 >receipt.json
    else
        sh "$here/../path_evidence.sh" --problem problem.cnf --replay "$proof/$label" >receipt.json
    fi
    jq -c --arg label "$label" '{($label): .}' receipt.json >>receipts
done <labels
xargs "$PATH_CONTROLS" inventory "$proof" <labels >/dev/null

if [ "$mutations" = yes ]; then session runtime_observer faults faults.json image; else echo '{}' >faults.json; fi
solver_version
jq -s --arg image "$(digest image)" --arg z3 "$version" --slurpfile sail sail.json \
    --slurpfile audit audit.json --slurpfile faults faults.json \
    '{image_sha256: $image, batch_sha256: $audit[0].regions.batch.sha256,
      regions: $audit[0].regions, pypcode: "4.1.0", language: "AARCH64:LE:64:v8A",
      sla: "4413de530fd253a480416a1e10a7b503dcc868fbfdff6a7a6f42035d306486df",
      pspec: "45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9",
      sail: ($sail[0] | del(.observations)), stop_pc: 136392, solver: $z3, certificates: add,
      runtime_rejected: $faults[0], rejected: $audit[0].rejected}' receipts
finished=yes
