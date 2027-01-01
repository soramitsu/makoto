#!/usr/bin/env bash
# Compile each projected statement, then check both Lean and the LRAT
# witness before the corresponding observation enters the receipt.
set -euo pipefail
export LC_ALL=C
native=$(cd "$(dirname "$0")/../.." && pwd -P)
usage() {
    echo 'usage: sh scalar_progress.sh IMAGE CORE OUT [--replay DIRECTORY]'
    echo '       sh scalar_progress.sh --slots IMAGE CORE OUT [--only WRITER]... [--physical DIRECT]'
}
invalid() { usage >&2; exit 2; }
slots=false
previous_root=
physical=
args=()
only=()
while (( $# )); do
    case $1 in
        --only=*|--physical=*|--replay=*)
            flag=${1%%=*}
            value=${1#*=}
            shift
            set -- "$flag" "$value" "$@" ;;
    esac
    case $1 in
        -h|--help) usage; exit 0 ;;
        --slots) slots=true ;;
        --only|--physical|--replay)
            [[ $# -gt 1 && -n $2 && $2 != -* && $2 != *$'\n'* ]] || invalid
            case $1 in
                --only) only+=("$2") ;;
                --physical) physical=$2 ;;
                --replay) previous_root=$2 ;;
            esac
            shift ;;
        -*) invalid ;;
        *) args+=("$1") ;;
    esac
    shift
done
[[ ${#args[@]} = 3 ]] || invalid
if $slots; then
    [[ -z $previous_root ]] || invalid
    mode=stores
else
    [[ -z $physical && ${#only[@]} = 0 ]] || invalid
    mode=progress
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/scalar.XXXXXXXX")
work=$(cd "$work" && pwd -P)
pending=
cleanup() {
    rm -rf "$work"
    if [[ -n $pending ]]; then rm -f "$pending"; fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
checker=${MAKOTO_SLOT_CLAIMS:-$(literal_build release/slot_claims)}
"$checker" --catalog >"$work/catalog"
catalog=$work/catalog
if (( ${#only[@]} )); then
    printf '%s\n' "${only[@]}" | jq -Rsc 'split("\n")[:-1] | unique' >"$work/only"
    if ! jq -ce --slurpfile subset "$work/only" '
        select(($subset[0] - .writers | length)==0) | .writers=$subset[0]' "$catalog" >"$work/filter"; then
        echo 'unknown scalar writer' >&2
        exit 2
    fi
    catalog=$work/filter
fi
if [[ -n $previous_root ]]; then previous_root=$(cd "$previous_root" && pwd -P); fi
if [[ -n $physical ]]; then physical=$(cd "$physical" && pwd -P); fi
image=${args[0]}
core=${args[1]}
mkdir -p -- "${args[2]}"
out=$(cd "${args[2]}" && pwd -P)
claims=$release/slot_claims
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
cp "$image" "$work/image"
cp "$core" "$work/core"
"$reader" ranges "$work/image" "$work/core" >"$work/ranges"
sh "$claims/observe.sh" "$mode" "$work" "$catalog" "$checker"

publish() {
    local name=$1 source=$2
    "$checker" --report "$work/request" "$work/image" "$source" >"$work/receipt"
    cmp "$image" "$work/image"
    cmp "$core" "$work/core"
    [[ ! -d $out/$name ]] || return 1
    pending=$(mktemp "$out/.receipt.XXXXXXXX")
    jq -aeS . "$work/receipt" >"$pending"
    mv "$pending" "$out/$name"
    pending=
}

progress() {
    local name id folder part previous
    : >"$work/entries"
    while read -r name id _; do
        folder=${name/::/-}
        part=$out/$folder
        previous=
        if [[ -n $previous_root ]]; then previous=$previous_root/$folder; fi
        "$checker" --finish "$work/$id" "$work/$id.code" >"$work/packet"
        mkdir -p "$part"
        jq -ejr '.[0]' "$work/packet" >"$part/ScalarProgress.lean"
        literal_lean "$part" ScalarProgress "$previous"
        jq -ce --arg key "$name" '{($key):.[1]}' "$work/packet" >>"$work/entries"
    done <"$work/plan"
    jq -cs '{kind:"progress",entries:add}' "$work/entries" >"$work/request"
    : >"$work/empty"
    publish scalar-progress.json "$work/empty"
    echo "Checked $(jq '.entries|length' "$work/receipt") scalar progress bounds"
}

compile() {
    sh "$release/guard_observer/compile.sh" "$1/$2.lean" "$1" "$3"
}
digest() { "$checker" --digest "$1"; }

store_control() {
    local id=$1 pc=$2
    "$checker" --mutate "$work/$id.code" >"$work/change"
    jq -ce --argjson pc "$pc" --slurpfile original "$work/$id" --slurpfile changed "$work/$id.control" \
        '{pc:($pc+.[0]),original:$original[0],changed:$changed[0]}' "$work/change" >"$work/control"
    "$checker" --control "$work/control" "$work/$id.code" "$claims/Access.lean.inc" >"$out/ScalarStoreMutation.lean"
    compile "$out" ScalarStoreMutation "$out"
    digest "$out/ScalarStoreMutation.lean" >"$work/hash"
    jq -ce --argjson pc "$pc" --rawfile proof "$work/hash" \
        '{pc:($pc+.[0]),original:.[1],mutated:.[2],proof_sha256:$proof}' "$work/change" >"$work/negative"
}

project() {
    "$checker" --scalar "$work/$1" "$work/$1.code" \
        "$claims/Access.lean.inc" "$claims/Bounds.lean.inc" "$claims/Spill.lean.inc" \
        "$claims/Physical.lean.inc" >"$work/packet"
    digest "$work/$1.code" >"$work/machine"
    jq -ce --rawfile hash "$work/machine" '.[3]+{machine_sha256:$hash}' "$work/packet" >"$work/row"
}

writer_proof() {
    local id=$1 part=$2 ns=SlotScalar$1
    project "$id"
    mkdir -p "$part"
    jq -jer '.[0]' "$work/packet" >"$work/theorem"
    printf '{"module":"%sProof","theorem":"%s.checked"}' "$ns" "$ns" >"$work/obligation"
    "$renderer" scoped "$work/obligation" "$work/theorem" "$native/core_axioms.lean.inc" >"$work/module"
    case $(head -n 1 "$work/module") in
        plain) ;;
        distance) literal_audit "$part" SliceDistance ;;
        *) exit 1 ;;
    esac
    sed '1d' "$work/module" >"$part/${ns}Proof.lean"
    literal_lean "$part" "${ns}Proof" ''
    jq -jer '.[1]' "$work/packet" >"$part/${ns}Spill.lean"
    compile "$part" "${ns}Spill" "$part"
    digest "$part/${ns}Spill.lean" >"$work/spill"
    digest "$part/${ns}Proof.lean" >"$work/bounds"
    digest "$part/refutation.lrat" >"$work/refutation"
    jq -ce --arg key "$3" --rawfile saved "$work/spill" --rawfile source "$work/bounds" \
        --rawfile lrat "$work/refutation" \
        '{($key):(.+{saved_bytes_sha256:$saved,source_sha256:$source,lrat_sha256:$lrat})}' \
        "$work/row" >>"$work/entries"
}

writers() {
    local name id pc
    renderer=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
    : >"$work/entries"
    : >"$work/selected"
    while read -r name id pc _; do
        if [[ $name = payload::write_bool ]]; then store_control "$id" "$pc"; fi
        if jq -e --arg key "$name" '.writers|index($key) != null' "$catalog" >/dev/null; then
            writer_proof "$id" "$out/${name/::/-}" "$name"
            printf '%s %s\n' "$name" "$id" >>"$work/selected"
        fi
    done <"$work/plan"
    jq -cs --slurpfile control "$work/negative" \
        '{kind:"slots",entries:add,control:$control[0]}' "$work/entries" >"$work/request"
    publish link-slot-scalars.json "$work/core"
}

physical_writers() {
    local name id ns part
    cp "$release/store_effects.lean.inc" "$out/StoreEffects.lean"
    cp "$release/slot_scalar_store.lean.inc" "$out/SlotScalarStore.lean"
    compile "$out" StoreEffects "$out:$physical"
    compile "$out" SlotScalarStore "$out:$physical"
    : >"$work/entries"
    while read -r name id; do
        ns=SlotScalar$id
        part=$out/${name/::/-}
        project "$id"
        jq -ce --arg key "$name" --slurpfile fresh "$work/row" \
            '{observed:$fresh[0],saved:.entries[$key]}' "$out/link-slot-scalars.json" >"$work/rebind"
        "$checker" --rebind "$work/rebind" "$part/${ns}Proof.lean" "$part/${ns}Spill.lean" >/dev/null
        jq -jer '.[2]' "$work/packet" >"$part/${ns}Native.lean"
        compile "$part" "${ns}Native" "$part:$out:$physical"
        digest "$part/${ns}Native.lean" >"$work/hash"
        jq -cn --arg key "$name" --rawfile proof "$work/hash" '{($key):$proof}' >>"$work/entries"
    done <"$work/selected"
    digest "$out/StoreEffects.lean" >"$work/model"
    digest "$out/SlotScalarStore.lean" >"$work/common"
    jq -cs --rawfile model "$work/model" --rawfile common "$work/common" \
        '{kind:"physical",entries:add,model:$model,common:$common}' "$work/entries" >"$work/request"
    publish physical-scalar-stores.json "$out/link-slot-scalars.json"
}

if $slots; then
    writers
    if [[ -n $physical ]]; then physical_writers; fi
    echo "Checked $(jq '.entries|length' "$out/link-slot-scalars.json") scalar writers"
else
    progress
fi
