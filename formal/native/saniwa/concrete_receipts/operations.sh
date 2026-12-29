#!/usr/bin/env bash
# Shared process operations for concrete CRC and writer proofs. The caller
# owns stage, tools, output, checker, receipts, kind, labels and import_roots.
declare here out lean_project library kind basis evidence verify
declare -a labels import_roots

run_concrete() { bash "$here/concrete.sh" "$@"; }

start_concrete() {
    stage=$(mktemp -d "$out/proofs-XXXXXXXX")
    output=$stage/evidence
    work=$(mktemp -d "$stage/private-XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    mkdir "$output"
    checker=$(sh "$here/concrete_checks/build.sh" "$work")
    receipts=$(sh "$here/concrete_receipts/build.sh" "$work")
    export MAKOTO_CONCRETE_CHECKS=$checker
    tools=$work/tools.json
}

copy_imports() {
    local job=$1 src obj source_hash object_hash found search home
    "$receipts" copies "$kind" "$job/closure" >"$job/copies"
    mkdir "$job/base"
    while IFS= read -r -d '' src; do
        IFS= read -r -d '' obj
        IFS= read -r -d '' source_hash
        IFS= read -r -d '' object_hash
        found=0
        for search in "${import_roots[@]}"; do
            if [[ -f "$search/$obj" ]]; then
                home=$search
                if [[ $home == "$library" ]]; then home=$lean_project; fi
                mkdir -p "$job/base/$(dirname "$obj")"
                "$receipts" copy "$home/$src" "$job/base/$src" "$source_hash"
                "$receipts" copy "$search/$obj" "$job/base/$obj" "$object_hash"
                found=1
                break
            fi
        done
        if (( !found )); then echo "missing compiled import $obj" >&2; return 1; fi
    done <"$job/copies"
}

build_concrete_base() {
    local job=$1
    copy_imports "$job"
    run_concrete compile "$tools" "$job/base" "$basis" "$job/basis" "$job/base"
    run_concrete compile "$tools" "$job/base" MakotoPkg.Goals "$job/goals" "$job/base"
    "$receipts" inventory "$job/base" >"$job/files"
    "$receipts" check-base "$kind" "$job/closure" "$job/files"
    "$receipts" identity "$kind" "$tools" "$job/files" "$job/machine" \
        "$job/base/MakotoPkg/Goals.lean" >"$job/plan"
}

unchanged() {
    "$receipts" inventory "$1/base" >"$1/after"
    cmp "$1/files" "$1/after" || { echo 'private verifier base changed' >&2; return 1; }
}

obtain_objects() {
    local i wrapper name producer=$work/producer
    if [[ -n $evidence ]]; then
        for i in 1 2; do
            "$checker" snapshot "$evidence/$i.a2.json" "$output/$i.a2.json"
        done
        return
    fi
    build_concrete_base "$producer"
    for i in 1 2; do
        name=${labels[i-1]}
        wrapper=$producer/one
        if [[ $i == 2 ]]; then wrapper=$producer/two; fi
        mkdir "$producer/$i"
        run_concrete compile "$tools" "$producer/$i" Wrapper "$wrapper" "$producer/base" "$producer/$i"
        run_concrete export "$tools" "$producer/base" "$producer/$i/Wrapper.olean" \
            "$output/$i.a2.json" "$producer/plan" "$i" "$name"
    done
    unchanged "$producer"
    rm -rf "$producer"
}

replay_objects() {
    local i
    build_concrete_base "$verify"
    worker=$(run_concrete worker "$tools" "$verify/worker")
    for i in 1 2; do
        run_concrete admit "$tools" "$worker" "$verify/base" "$verify/plan" "$i" "${labels[i-1]}" \
            "$output/$i.a2.json" "$verify/$i.counts" >"$verify/$i.verdict"
    done
    "$receipts" wrong "$verify/plan" >"$verify/wrong.a2.json"
    run_concrete admit "$tools" "$worker" "$verify/base" "$verify/plan" 1 "${labels[0]}" \
        "$verify/wrong.a2.json" >"$verify/wrong.verdict"
}

publish_concrete() {
    local report=$1 mode=produce
    if [[ $evidence ]]; then mode=replay; fi
    unchanged "$verify"
    "$receipts" report "$kind" "$verify/plan" "$tools" "$verify/machine" "$verify/files" \
        "$verify/receipt" "$output" "$verify" "${stage##*/}" "$mode" >"$work/result"
    cp "$work/result" "$stage/$report"
    mv "$work/result" "$out/$report"
}
