#!/usr/bin/env bash
# Sourced by the two nested-loan drivers. The two independent readers
# reconstruct the Lean statements and check the replay dependency graph.

certificate_sources() {
    local model=$s1/nested_loan/observer k
    cp "$s1/../NativeProof/scalar_sources/receipts/Header.lean.in" "$job/header"
    "$S1_BORROW" config "$model" >"$job/config"
    "$S1_BORROW" kernel "$job" >"$job/kernel"
    "$S1_BORROW" common "$job" "$job/cases" >"$job/hyps"
    "$SCALAR_SOURCES" --projected "$job/hyps" >"$job/projected"
    "$S1_BORROW" signed "$job" "$job/cases" >"$job/signed"
    "$S1_BORROW" generate "$job" "$job/cases" >"$job/tags"
    printf '{}' >"$job/empty-object"
    cert() { "$S1_LOAN_OBSERVER" cert "$1" "$job/config" "$job/$2" >"$job/$3"; }
    cert kernel kernel BorrowCertKernel.lean
    cert signed signed BorrowCertSigned.lean
    for k in 0 1 2 3; do cert runs "$k.runs" "BorrowCertRun$k.lean"; done
    for k in 0 1 2 3 4 5; do
        cert core "Index$k/witness" "BorrowCertCore$k.lean"
        cert index "$k.index" "BorrowCertIndex$k.lean"
    done
    cert audit empty-object proof-audit
    "$S1_BORROW" proofs "$job" "$s1" >"$job/digests"
    printf '%s\n' support certificates digests >"$job/base-list"
    cp "$job/base-list" "$job/all-list"
    if (( tagged )); then
        "$S1_LOAN_OBSERVER" tag-sources evidence "$job/tags" "$model/templates/tagged.lean.in" >"$job/tagged"
        "$S1_BORROW" tags "$job" "$s1" >"$job/modules"
        echo modules >"$job/tag-list"
        cat "$job/tag-list" >>"$job/all-list"
    fi
}

closed_graph() {
    local name
    "$S1_BORROW" groups "$job" "$job/all-list" >"$job/all-groups"
    "$S1_LOAN_OBSERVER" replay closed "$job/all-groups" "$job/blank" >/dev/null
    while read -r name; do
        echo "$name" >"$job/one-stage"
        "$S1_BORROW" groups "$job" "$job/one-stage" >"$job/$name.groups"
    done <"$job/all-list"
}

check_logs() {
    local dir=$1 list=$2 name
    while read -r name; do
        "$S1_LOAN_OBSERVER" replay check "$job/$name.groups" "$dir/$name.log" >/dev/null
    done <"$list"
}

link_sources() {
    cp "$prelude" "$job/prelude"
    "$S1_BORROW" link-config "$s1/nested_loan/observer" >"$job/link-config"
    "$S1_BORROW" series "$job" "$bundle" "$s1/nested_loan" "$pins" >"$job/link"
    "$S1_LOAN_OBSERVER" link series "$job/link-config" "$job/link" >"$job/link-output"
    "$S1_BORROW" stages "$job" >"$job/link-list"
    cat "$job/link-list" >>"$job/all-list"
}

# The scheduler accepts module names only. Keep any compiler output
# separate from the ordered transcript used in the signed reports.
elaborate() (
    local name=$1 rel=${1//./\/}
    local flags=(-DwarningAsError=true -s 131072 -j 1)
    case $name in
        Makoto.*|audit.NativeProof.*|AxiomCheck|CoreJson|CoreBytes) ;;
        *) flags+=(-DautoImplicit=false) ;;
    esac
    cd "$tree"
    export LEAN_PATH=$tree LEAN_NUM_THREADS=1
    lean "${flags[@]}" -o "$rel.olean" "$rel.lean" >&2
    leanchecker "$name" >&2
    test -f "$rel.olean"
)

finish_wave() {
    local pid failed=0
    for pid in "${pending[@]+"${pending[@]}"}"; do wait "$pid" || failed=1; done
    pending=()
    return "$failed"
}

replay_stage() {
    local stage=$1 name layer count=0
    local pending=()
    "$S1_PACKAGE" incremental "$job/$stage" "$tree" >"$job/$stage.layers"
    while IFS= read -r layer; do
        for name in $layer; do
            echo "Checking $name"
            elaborate "$name" </dev/null &
            pending+=("$!")
            count=$((count+1))
            if (( ${#pending[@]} >= jobs )); then finish_wave; fi
        done
        finish_wave
    done <"$job/$stage.layers"
    echo "Replayed $count Lean modules."
}

replay_list() {
    local list=$1 target=$2 name
    if [[ $target ]]; then cp "$job/version" "$target/version.log"; fi
    while read -r name; do
        echo "Replaying $name"
        replay_stage "$name" >"$job/$name.log"
        "$S1_LOAN_OBSERVER" replay check "$job/$name.groups" "$job/$name.log" >/dev/null
        if [[ $target ]]; then cp "$job/$name.log" "$target/"; fi
    done <"$list"
}

identity_vm() (
    local tags=() label
    "$S1_BORROW" labels "$pins" >"$job/labels"
    while read -r label; do tags+=("$label"); done <"$job/labels"
    cd "$tree"
    export LEAN_PATH=$tree LEAN_NUM_THREADS=1
    lean -j1 -s131072 -DwarningAsError=true -DautoImplicit=false --run BorrowCertIdentityCheck.lean \
        "$bundle" "$observed" "$prelude" "$s1/nested_loan/Definitions.lean.inc" "${tags[@]}" >"$job/identity-vm.log"
    "$S1_BORROW" vm "$pins" >"$job/expected"
    cmp "$job/expected" "$job/identity-vm.log"
    if [[ $save_base ]]; then cp "$job/identity-vm.log" "$save_base/"; fi
)

rebuild() {
    local tree=$job/lean
    mkdir "$tree"
    lean --version >"$job/version"
    [[ $(<"$job/version") == 'Lean (version 4.30.0,'* ]] || { echo 'Expected Lean 4.30.0' >&2; return 1; }
    replay_list "$job/base-list" "$save_base"
    identity_vm
    if (( tagged )); then
        if [[ $save_tags ]]; then mkdir "$save_tags"; fi
        replay_list "$job/tag-list" "$save_tags"
    fi
    if (( linked )); then
        if [[ $save_link ]]; then mkdir "$save_link"; fi
        replay_list "$job/link-list" "$save_link"
    fi
    "$S1_BORROW" compare "$job" "$job/all-list" "$tree" >/dev/null
}

publish_report() {
    local dir=$1 file=$2 save=$3
    "$S1_PACKAGE" encode "$job/$file" >"$job/$file.json"
    if [[ $save ]]; then
        ( set -C; cat "$job/$file.json" >"$dir/report.json" )
    else
        cmp "$job/$file.json" "$dir/report.json"
    fi
}

certificate_reports() {
    check_logs "$folder" "$job/base-list"
    "$S1_BORROW" inventory "$job" "$job/base-list" >"$job/base-inventory"
    "$S1_BORROW" manifest "$job" "$folder" "$pins" >"$job/manifest"
    publish_report "$folder" manifest "$save_base"
    jq -r '"Matched \(.modules|length) Lean modules and \(.conclusions|length) audited conclusions.",
        "Matched \(.indices|length) native releases, \(.totals.files) certificates, \(.totals.branches) kernel calls and \(.totals.rows) signed rows."' "$job/manifest"
    if (( tagged )); then
        check_logs "$tag_folder" "$job/tag-list"
        "$S1_BORROW" inventory "$job" "$job/tag-list" >"$job/tag-inventory"
        "$S1_LOAN_OBSERVER" tag-report evidence "$job/manifest" "$job/tag-names" >"$job/tag-summary"
        "$S1_BORROW" tag-report "$job" "$tag_folder" >"$job/tag-report"
        publish_report "$tag_folder" tag-report "$save_tags"
        jq -r '"Matched 96 ordered evidence SHA-256 bindings over \(.payload_bytes) witness bytes, \(.modules|length) additional modules and \(.conclusions|length) audited conclusions."' "$job/tag-report"
    fi
}

link_report() {
    check_logs "$link_folder" "$job/link-list"
    "$S1_BORROW" inventory "$job" "$job/link-list" >"$job/link-inventory"
    "$S1_BORROW" link-report "$job" "$link_folder" >"$job/link-report"
    publish_report "$link_folder" link-report "$save_link"
    jq -r '"Matched \(.releases|length) Ofudas, \([.counts[].bindings]|add) ordered bindings and \([.counts[].distinct]|add) distinct payloads including the original evidence tags.",
        "Matched \(.modules|length) additional Lean modules and \(.conclusions|length) audited conclusions."' "$job/link-report"
}

emit_sources() {
    local name
    mkdir "$emit"
    while read -r name; do
        "$S1_PACKAGE" incremental "$job/$name" "$emit" >/dev/null
    done <"$job/all-list"
    "$S1_BORROW" compare "$job" "$job/all-list" "$emit" >/dev/null
    echo "Wrote the verified source inventory to $emit"
}
