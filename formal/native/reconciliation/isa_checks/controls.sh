#!/bin/sh
# usage: controls.sh SUITE Z3 TOOLS [ENGINE]
# Answer the requests of one suite with the programs in TOOLS and compare
# the answers with the recorded ones. SUITE is safety, architecture,
# external or relocated. tools.sh builds TOOLS. ENGINE is the output
# directory of pcode_effects/engine.sh, for the last two suites.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo 'usage: controls.sh SUITE Z3 TOOLS [ENGINE]' >&2
    exit 2
fi
suite=$1
z3=$(command -v "$2")
tools=$(CDPATH='' cd -- "$3" && pwd)
case $suite in
    safety|architecture) ;;
    external|relocated) engine=$(CDPATH='' cd -- "${4:?the suite $suite needs ENGINE}" && pwd) ;;
    *) echo "unknown suite $suite" >&2; exit 2 ;;
esac
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-controls.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cd "$dir"
if [ "$suite" = relocated ]; then set -- "$suite" "$here/summary.json"; else set -- "$suite"; fi
"$tools/isa_checks" requests "$@" >requests.json

# Keep an answer, or the refusal on standard error in quotes.
answer() {
    code=0
    "$@" >answer 2>refusal || code=$?
    if [ "$code" = 0 ] && [ -s answer ]; then jq -c . answer >>given
    else jq -Rsc 'rtrimstr("\n")' refusal >>given
    fi
}

separated() { addresses request.json pairs.json && jq .separated_pairs pairs.json; }

# One request of the suites that several programs answer. Requests for
# runtime_observer have a null here.
given() {
    jq -c '.[1:]' row.json >request.json
    case $(jq -r '.[0]' row.json) in
        layout) answer "$tools/object_layout" layout request.json ;;
        footprints)
            jq -c '.[0]' request.json >ranges.json
            answer "$tools/object_layout" ranges ranges.json ;;
        addresses) answer separated ;;
        sail)
            jq -j '.[0]' request.json >instrs64.sail
            jq -c '{scope:"base",words:[],spellings:.}' "$here/../sail_masks/spellings.json" >words.json
            answer "$tools/sail_masks" decode instrs64.sail words.json ;;
        extract)
            jq -c --slurpfile names "$here/../sail_masks/spellings.json" \
                '{clause:.[:-1],word:.[-1],spellings:$names[0]}' request.json >fields.json
            answer "$tools/sail_masks" extract fields.json ;;
        ext)
            jq -c '{Q:.[1],imm4:.[2],Rd:.[3],Rn:.[4],Rm:.[5]}' request.json >fields.json
            answer "$tools/sail_masks" ext fields.json ;;
        inventory)
            printf "$(jq -r '.[0] | "\\x\(.[6:8])\\x\(.[4:6])\\x\(.[2:4])\\x\(.[0:2])"' request.json)" >word
            "$tools/runtime_observer" operands batch word >operands.json
            jq -c --slurpfile ops operands.json \
                '[{image_sha256:"test",batch:{accesses:.[1]},caller:{accesses:[]}},"test",$ops[0]]' \
                request.json >inventory.json
            answer "$tools/object_layout" inventory inventory.json ;;
        summary)
            jq -c '.[0]' request.json >summary.json
            "$tools/handler_checks" expected >handler.json
            answer attached ;;
        *) echo null >>given ;;
    esac
}

attached() { "$tools/relocation" attach summary.json handler.json >attached.json && jq .relocated.reports attached.json; }

collect() {
    : >given
    jq -c '.[]' requests.json >rows
    while read -r row; do
        printf '%s\n' "$row" >row.json
        given
    done <rows
    jq -cs . given >given.json
}

case $suite in
    safety)
        spans
        "$tools/isa_checks" span-result spans.json >names.json
        session access_observer safety observed.json requests.json names.json ;;
    architecture)
        collect
        session runtime_observer architecture raw.json requests.json given.json
        jq -Scj . raw.json >observed.json ;;
    external)
        "$tools/pcode_checks" translations requests.json >words
        "$engine/translate" "$engine/AARCH64.sla" <words >pcode
        "$tools/pcode_checks" graphs requests.json >graphs.json
        jq -c '.[]' graphs.json >graphs
        : >circuits
        while read -r row; do
            printf '%s\n' "$row" >graph.json
            "$tools/symbolic_circuit" words sleigh graph.json >circuit.json
            jq -c . circuit.json >>circuits
        done <graphs
        jq -cs . circuits >bits.json
        session pcode_checks external requests.json pcode bits.json observed.json ;;
    relocated)
        collect
        "$tools/relocation" plan >plan.json
        "$tools/runtime_observer" model requests.json >image
        "$tools/runtime_observer" words image plan.json >words
        "$engine/translate" "$engine/AARCH64.sla" <words >pcode
        session runtime_observer relocated raw.json requests.json plan.json pcode given.json
        # The third answer lists the refused edits, which relocation checks.
        jq -c '.[3]' raw.json >edits.json
        "$tools/relocation" controls edits.json >rejected.json
        jq -cj --slurpfile edits rejected.json '.[3] = $edits[0]' raw.json >observed.json ;;
esac
"$tools/isa_checks" check "$suite" observed.json
finished=yes
