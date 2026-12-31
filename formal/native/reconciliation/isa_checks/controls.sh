#!/bin/sh
# usage: controls.sh SUITE Z3 TOOLS [ENGINE | UNICORN]
# Answer the requests of one suite with the programs in TOOLS and compare
# the answers with the recorded ones. SUITE is steps, safety,
# architecture, external or relocated. tools.sh builds TOOLS. ENGINE is
# the output directory of pcode_effects/engine.sh, for the last two
# suites. UNICORN is the Unicorn package directory with include and lib,
# for steps.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo 'usage: controls.sh SUITE Z3 TOOLS [ENGINE | UNICORN]' >&2
    exit 2
fi
suite=$1
z3=$(command -v "$2")
tools=$(CDPATH='' cd -- "$3" && pwd)
case $suite in
    safety|architecture) ;;
    steps) sdk=$(CDPATH='' cd -- "${4:?the suite steps needs UNICORN}" && pwd) ;;
    external|relocated) engine=$(CDPATH='' cd -- "${4:?the suite $suite needs ENGINE}" && pwd) ;;
    *) echo "unknown suite $suite" >&2; exit 2 ;;
esac
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-controls.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cd "$dir"
case $suite in external|relocated) model ;; esac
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
            # Octal escapes of the four bytes, the last hexadecimal pair first.
            jq -r '.[0] | explode | map(if . > 96 then . - 87 else . - 48 end) as $d |
                [3, 2, 1, 0 | 16*$d[2*.] + $d[2*.+1] |
                 "\\\(. / 64 | floor)\(. / 8 % 8 | floor)\(. % 8)"] | add' request.json >escapes
            printf "$(cat escapes)" >word
            "$tools/runtime_observer" operands batch word >operands.json
            jq -c --slurpfile ops operands.json \
                '[{image_sha256:"test",batch:{accesses:.[1]},caller:{accesses:[]}},"test",$ops[0]]' \
                request.json >inventory.json
            answer "$tools/object_layout" inventory inventory.json ;;
        summary)
            jq -c '.[0]' request.json >summary.json
            "$tools/handler_checks" expected >handler.json
            answer attached ;;
        *)
            case $suite:$(jq -r '.[0]' row.json) in
                architecture:load) ;;
                relocated:init|relocated:effects|relocated:continuation|relocated:controls) ;;
                relocated:memory|relocated:register|relocated:instruction) ;;
                relocated:*) echo 'unknown counter request' >&2; return 1 ;;
                *) echo 'unknown architecture request' >&2; return 1 ;;
            esac
            echo null >>given ;;
    esac
}

# One request of steps that does not need the symbolic batch.
stepped() {
    jq -c '.[1:]' row.json >request.json
    case $(jq -r '.[0]' row.json) in
        run)
            jq -c '{closure:12416,adapter:67980,batch:281040} as $at |
                [[.[0], $at[.[0]] + 4*.[1], .[2], .[3]]]' request.json >case.json
            steps case.json verdict.json
            jq -c '.[0][0]' verdict.json >>given ;;
        image)
            size=$(jq '.[0]' request.json)
            : >image
            if [ "$size" != 0 ]; then head -c "$size" /dev/zero | tr '\0' '\377' >image; fi
            answer bodies image ;;
        decode)
            head -c "$(jq '.[0]' request.json)" /dev/zero >code
            answer "$tools/symbolic_batch" edges code ;;
        extend|shift|symbolic_shift)
            sed -n "$((count+1))p" graphs >graph.json
            answer circuit ;;
        proof)
            sed -n "$((count+1))p" graphs >row
            jq -c '.[:1]' row >graph.json
            rm -rf evidence
            mkdir evidence
            "$tools/symbolic_circuit" expression paths false.json >evidence/problem.cnf
            jq -j '.[1]' request.json >evidence/refutation.lrat
            "$tools/symbolic_circuit" expression paths graph.json >problem.cnf
            answer sh "$here/../path_evidence.sh" --problem problem.cnf --replay evidence ;;
        symbolic|unrecorded|selector) echo null >>given ;;
        *) echo 'unknown step request' >&2; return 1 ;;
    esac
    count=$((count+1))
}

circuit() { "$tools/symbolic_circuit" words paths graph.json >bits.json && jq '.[0]' bits.json; }

attached() { "$tools/relocation" attach summary.json handler.json >attached.json && jq .relocated.reports attached.json; }

collect() {
    : >given
    jq -c '.[]' requests.json >rows
    while read -r row; do
        printf '%s\n' "$row" >row.json
        "$1"
    done <rows
    jq -cs . given >given.json
}

case $suite in
    steps)
        emulator "$sdk"
        "$tools/symbolic_batch" graphs requests.json >graphs
        echo '[["proof",false]]' >false.requests
        "$tools/symbolic_batch" graphs false.requests >row
        jq -c '.[:1]' row >false.json
        count=0
        collect stepped
        session symbolic_batch selectors selectors requests.json
        mv given.json direct.json
        : >given
        while read -r row; do
            printf '%s\n' "$row" >terms.json
            answer "$tools/path_schedule" pairs terms.json
        done <selectors
        jq -cs . given >orders.json
        session symbolic_batch answers answers.json requests.json orders.json
        jq -cj --slurpfile direct direct.json 'to_entries | map(.value // $direct[0][.key])' answers.json >observed.json ;;
    safety)
        spans
        "$tools/isa_checks" span-result spans.json >names.json
        session access_observer safety observed.json requests.json names.json ;;
    architecture)
        collect given
        session runtime_observer architecture raw.json requests.json given.json
        jq -Scj . raw.json >observed.json ;;
    external)
        "$tools/pcode_checks" translations requests.json >words
        sleigh words pcode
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
        collect given
        "$tools/relocation" plan >plan.json
        "$tools/runtime_observer" model requests.json >image
        "$tools/runtime_observer" words image plan.json >words
        sleigh words pcode
        session runtime_observer relocated raw.json requests.json plan.json pcode given.json
        # The third answer lists the refused edits, which relocation checks.
        jq -c '.[3]' raw.json >edits.json
        "$tools/relocation" controls edits.json >rejected.json
        jq -cj --slurpfile edits rejected.json '.[3] = $edits[0]' raw.json >observed.json ;;
esac
"$tools/isa_checks" check "$suite" observed.json
echo
finished=yes
