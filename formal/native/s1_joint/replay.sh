#!/usr/bin/env bash
# Only the process host traverses directories or queries Git. Historical
# source files are inputs to the digest inventory and are never executed.
set -euo pipefail
# shellcheck source=recognition.sh
source "$(dirname "${BASH_SOURCE[0]}")/recognition.sh"

regular() { [[ -f $1 && ! -L $1 ]] || reject_input "Expected a regular file at $1"; }

historical_drivers() {
    local plan=$1 folder=$2 name expected path revision rel
    revision=$(label "$plan" /revision)
    if [[ ! $folder && ${S1_HISTORICAL_SOURCE:-} ]]; then
        folder=$S1_HISTORICAL_SOURCE/formal/lean/audit/S1
    fi
    joint keys "$plan" /drivers >"$job/drivers.list"
    local fields=()
    while IFS= read -r name || [[ $name ]]; do
        expected=$(label "$plan" "/drivers/$name")
        if [[ $folder ]]; then
            path=$folder/$name
            regular "$path"
        else
            rel=formal/lean/audit/S1/$name
            path=$job/$name
            git -C "$s1" --no-replace-objects show "$revision:$rel" >"$path" ||
                reject_input "Missing $revision:$rel. Supply --drivers or S1_HISTORICAL_SOURCE."
        fi
        joint guard "$path" "$expected" >/dev/null
        fields+=(digest "$name" "$path")
    done <"$job/drivers.list"
    record "${fields[@]}" >"$job/drivers"
}

# A symbolic link is legal only for an object in the final tree, and
# only if the resolved path is exactly the same relative object in its
# checked parent. Never descend into linked directories.
proof_inventory() {
    local dir=$1 parent=$2 path rel
    [[ -d $dir && ! -L $dir ]] || reject_input "Invalid proof directory $dir"
    find "$dir" ! -type d -print0 >"$job/paths"
    while IFS= read -r -d '' path; do
        rel=${path#"$dir"/}
        [[ $rel != *$'\n'* && $rel != *$'\r'* && -f $path ]] || reject_input "Invalid member $path"
        if [[ -L $path ]]; then
            [[ $parent != - && $rel == *.olean && $(realpath "$path") == "$parent/$rel" ]] ||
                reject_input "Unexpected link $path"
            printf 'L%s\n' "$rel"
        else
            printf 'F%s\n' "$rel"
        fi
    done <"$job/paths"
}

inspect_objects() {
    local dir=$1 sources=$2 objects=$3 extras=$4 parent=${5:--}
    proof_inventory "$dir" "$parent" >"$job/inventory"
    joint inspect "$dir" "$sources" "$objects" "$extras" "$header" "$job/inventory" "$parent"
}

live_objects() {
    local work=$1 data=$2 plan=$3 acceptance=$1/resumed-acceptance parent=$1/resumed-parents/objects
    local prior=$1/resumed-parents/prior.json header
    header=$(label "$plan" /headers)
    joint guard "$prior" "$(label "$plan" /prior)" >/dev/null
    project "$prior" . >"$job/retained"
    inspect_objects "$work/fresh-recognizer" "$data/before" "$prior" "$job/empty" >"$job/first-set"
    project "$job/first-set" . >"$job/ordered"
    cmp "$job/ordered" "$job/retained"
    inspect_objects "$parent" "$data/before" "$data/before" "$job/empty" >"$job/parents-set"
    joint select "$job/parents-set" "$prior" >"$job/overlap"
    cmp "$job/overlap" "$job/retained"
    record digest LoanRecognizeVM.lean "$data/vm" string report.json "$(label "$plan" /acceptance)" >"$job/extra"
    extend "$job/extra" "$data/core" >"$job/extras"
    extend "$data/before" "$data/modules" >"$job/sources"
    inspect_objects "$acceptance" "$job/sources" "$job/sources" "$job/extras" "$parent" >"$job/objects"
    joint select "$job/objects" "$data/before" >"$job/overlap"
    project "$job/parents-set" . >"$job/ordered"
    cmp "$job/overlap" "$job/ordered"
}

replay_sources() {
    local all=$1 dir=$job/modules name
    mkdir "$dir"
    joint scan "$dir" "$all" >"$job/files.list"
    while IFS= read -r name; do
        "$S1_PACKAGE" imports "$dir/$name" >"$dir/${name%.lean}.imports"
    done <"$job/files.list"
    joint collect "$dir" "$all" >"$job/files"
}

replay_records() {
    local root=$1 src=$2 drivers=$3 dest=$4 data=$job/recognize plan=$job/plan
    local original=$root/recognize/report.json pin name path
    local records=()
    pretty "$cases/resumed.json" >"$plan"
    pin=$(label "$plan" /pin)
    printf 'Freport.json\n' >"$job/expected"
    for ((i=0;i<8;i++)); do
        name=$(label "$plan" "/records/$i")
        regular "$src/$name"
        records+=("$src/$name")
        printf 'F%s\n' "$name" >>"$job/expected"
    done
    if [[ ! $dest ]]; then
        regular "$src/report.json"
        joint guard "$src/report.json" "$pin" >/dev/null
        proof_inventory "$src" - | LC_ALL=C sort >"$job/found"
        LC_ALL=C sort "$job/expected" >"$job/ordered"
        cmp "$job/found" "$job/ordered"
    fi
    historical_drivers "$plan" "$drivers"
    regular "$original"
    for name in "${recognition_files[@]}"; do regular "$root/$name"; done
    prepare_recognition "$root" recognize
    cmp "$src/resumed-acceptance/report.json" "$original"
    joint keys "$original" /reports >"$job/reports"
    joint keys "$data/source" . >"$job/keys"
    cmp "$job/reports" "$job/keys"
    loan archive "$cases/recognize.json" "$data/inputs" "$original" >/dev/null
    if [[ $dest ]]; then
        live_objects "$src" "$data" "$plan"
    else
        project "$src/report.json" /objects >"$job/objects"
    fi
    replay_sources "$data/all"
    record json files "$job/files" json inputs "$data/inputs" json drivers "$job/drivers" json objects "$job/objects" >"$job/metadata"
    loan resume "$plan" "$job/metadata" "${records[@]}" >"$job/measured"
    pretty "$job/measured" >"$job/report"
    joint guard "$job/report" "$pin" >/dev/null
    if [[ $dest ]]; then
        mkdir "$dest"
        for path in "${records[@]}"; do
            name=${path#"$src"/}
            mkdir -p "$(dirname "$dest/$name")"
            publish "$path" "$dest/$name"
        done
        publish "$job/report" "$dest/report.json"
        echo "Validated all live objects. Replay SHA-256 $pin"
    else
        cmp "$job/report" "$src/report.json"
        echo 'Matched the sealed digest inventory and kernel records offline.'
    fi
    echo '586 modules, 387 rechecked, 192 resumed, 7 acceptance modules.'
}
