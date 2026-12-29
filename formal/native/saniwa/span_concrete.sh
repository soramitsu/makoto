#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# Produce or independently replay the two concrete span transfer proofs.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
lean_project=$(cd "$here/../../lean" && pwd -P)
library=$lean_project/.lake/build/lib/lean
# shellcheck source=readers.sh
source "$here/readers.sh"
# shellcheck source=concrete_receipts/operations.sh
source "$here/concrete_receipts/operations.sh"
# shellcheck source=span_bridge/operations.sh
source "$here/span_bridge/operations.sh"

usage() {
    echo 'usage: bash span_concrete.sh RECEIPT PUBLIC OUT [--evidence DIR]'
}
bad() { usage >&2; exit 2; }
evidence=''
files=()
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --evidence)
            (( $# >= 2 )) && [[ $2 && $2 != --* ]] || bad
            evidence=$2; shift 2 ;;
        --evidence=*) evidence=${1#*=}; [[ $evidence ]] || bad; shift ;;
        --) shift; files+=("$@"); break ;;
        -*) bad ;;
        *) files+=("$1"); shift ;;
    esac
done
(( ${#files[@]} == 3 )) || bad
receipt=$(realpath "${files[0]}")
public=$(realpath "${files[1]}")
mkdir -p "${files[2]}"
out=$(cd "${files[2]}" && pwd -P)
kind=span basis=SpanConcreteBasis
labels=(encoder::write_field encoder::write_bytes)
start_concrete
verify=$work/verify

prepare_inputs() {
    local job=$1 tree public_tree
    mkdir "$job"
    "$checker" snapshot "$receipt" "$job/receipt"
    "$checker" snapshot "$public" "$job/public"
    tree=$("$receipts" archive "$receipt" "$job/receipt")
    public_tree=$("$receipts" archive "$public" "$job/public")
    "$checker" snapshot "$public_tree/inputs/image" "$job/image"
    "$checker" snapshot "$public_tree/inputs/artifact" "$job/core"
    "$checker" snapshot "$public_tree/inputs/ofuda" "$job/ofuda"
    "$receipts" span-inputs "$job/image" "$job/core" "$job/ofuda" "$job/receipt" "$job/public" >"$job/modules"
    span_declarations "$job" bridge
    "$receipts" closure span "$job/receipt" "$job/modules" "$job/source" >"$job/closure"
    cmp "$tree/bridge/SpanTransfer.lean" "$job/source" || { echo 'different regenerated bridge' >&2; exit 1; }
    import_roots=("$tree/callee" "$public_tree" "$public_tree/full-word" "$library" "$public_tree/block" "$public_tree/block/words")
    "$checker" models span "$job/source" "$job"
}

# A generic process failure is insufficient. Check the exact reason from
# the plan validator, kernel environment or independent wire reader.
refuse() {
    local reason=$1
    shift
    if run_concrete "$@" >"$verify/stdout" 2>"$verify/stderr"; then
        echo "accepted control for $reason" >&2
        exit 1
    fi
    if ! grep -qF "$reason" "$verify/stderr"; then
        cat "$verify/stderr" >&2
        exit 1
    fi
}

span_controls() {
    local n
    local -a replay=(admit "$tools" "$worker" "$verify/base")
    refuse 'concrete label and ordinal differ' "${replay[@]}" "$verify/plan" 1 "${labels[1]}" "$output/1.a2.json"
    "$receipts" missing "$verify/plan" >"$verify/missing"
    "$receipts" excluded "$verify/plan" >"$verify/excluded"
    refuse 'different concrete verifier imports' "${replay[@]}" "$verify/missing" 1 "${labels[0]}" "$output/1.a2.json"
    refuse 'producer theorem in replay base' "${replay[@]}" "$verify/excluded" 1 "${labels[0]}" "$output/1.a2.json"
    "$receipts" substitutions "$verify/closure" "$verify/base" >"$verify/substitutions"
    for n in 1 2; do
        refuse W0103 decode "$tools" "$verify/plan" "$n" "${labels[n-1]}" "$output/$((3-n)).a2.json"
    done
}

span_tools
prepare_inputs "$work/producer"
run_concrete tools >"$tools"
obtain_objects
prepare_inputs "$verify"
replay_objects
span_controls
publish_concrete span-concrete.json
echo 'Saniwa admitted both concrete Norito caller and callee heap-effect theorems.'
