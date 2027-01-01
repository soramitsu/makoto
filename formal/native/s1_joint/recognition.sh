#!/usr/bin/env bash
# Produce the two parent trees once and join their verified import closures.
set -euo pipefail
# shellcheck source=proof.sh
source "$(dirname "${BASH_SOURCE[0]}")/proof.sh"

canonical_release() {
    local folder=$1 out=$2 plan=$cases/canonical.json
    local frozen=$cases/lengths/plan.json
    bash "$s1/open_cases/host.sh" identity "$folder/release" "$s1/$(label "$plan" /fixture)" \
        29 "$(label "$plan" /archive)" >"$out/identity"
    joint guard "$folder/rust.json" "$(label "$plan" /trace)" >/dev/null
    loan trace "$folder/rust.json" >"$out/traced"
    printf '%s\n' main::relay#s7.bounds.1 main::count#s5.precondition.1 \
        main::dispatch#s2.disjoint.1 O0804 >"$out/refusals"
    save_record string tool "$(label "$frozen" /compiler)" string observer "$(label "$frozen" /observer)" \
        json release "$out/identity" json trace "$out/traced" lines refused "$out/refusals" >"$out/release"
}

complete_projection() {
    local out=$1 top=$2
    extend "$out/prior" "$out/source" >"$out/all"
    closure "$out/all" "$top" >"$out/reachable"
    cmp "$out/all" "$out/reachable"
    proof_digests "$out"
}

proof_scripts() {
    local key=$1 out=$2 walk=$3
    theorems "$key" >"$out/audit"
    loan walk "$cases/$key.json" "$cases/$walk.lean.in" >"$out/scan"
    cp "$s1/$(label "$cases/$key.json" /main)" "$out/vm"
    record digest audit "$out/audit" digest "${4:-walk}" "$out/scan" digest vm "$out/vm" >"$out/scripts"
}

canonical_sources() {
    local root=$1 group=$2 prior=$3 out=$4
    [[ $(joint size "$prior" .) == 526 ]] || { echo 'expected 526 prior sources' >&2; exit 1; }
    cp "$prior" "$out/prior"
    loan grouped "$group/inventory.json" "$root/nested/inventory.json" "$group/definitions.txt" \
        "$root/nested/definitions.txt" "$cases/GroupedClaims.lean.in" >"$out/claims"
    loan sample "$group/core.json" "$cases/Canonical.lean.in" >"$out/data"
    record text LoanCanonicalClaims "$out/claims" text LoanCanonicalData "$out/data" >"$out/generated"
    surface canonical "$out/generated" >"$out/source"
    complete_projection "$out" LoanCanonicalControls
    proof_scripts canonical "$out" GroupedWalk dependencies
    record json prior "$out/before" json modules "$out/modules" json release "$out/release" \
        json scripts "$out/scripts" >"$out/inputs"
}

prepare_canonical() {
    local root=$1 folder=$2
    mkdir "$job/canonical"
    canonical_release "$folder" "$job/canonical"
    cmp "$folder/release.json" "$job/canonical/release"
    prepare_flow "$root" sparse
    canonical_sources "$root" "$folder/release" "$job/sparse/all" "$job/canonical"
}

recognition_files=(nested/core.json canonical/release/core.json)

recognition_stage() {
    local key=$1 root=$2 prior=$3 out=$4 top
    cp "$prior" "$out/prior"
    surface "$key" >"$out/source"
    case $key in
        frames) top=LoanCanonicalFrames ;;
        rules) top=LoanCanonicalRulesApplied ;;
        recognize) top=LoanRecognizeRefuse ;;
        *) return 2 ;;
    esac
    complete_projection "$out" "$top"
    local fields=(json imports "$out/before" json proof "$out/modules")
    if [[ $key == frames ]]; then
        theorems frames >"$out/audit"
        fields+=(string cold "$(label "$cases/cold.json" /pin)" string canonical "$(label "$cases/canonical.json" /pin)"
            digest audit "$out/audit")
    else
        proof_scripts "$key" "$out" "$key"
        fields+=(json scripts "$out/scripts")
        if [[ $key == rules ]]; then
            fields+=(string frame "$(label "$cases/frames.json" /pin)")
        else
            record digest nested/core.json "$root/nested/core.json" \
                digest canonical/release/core.json "$root/canonical/release/core.json" >"$out/core"
            fields+=(string rules "$(label "$cases/rules.json" /pin)" json core "$out/core")
        fi
    fi
    record "${fields[@]}" >"$out/inputs"
}

prepare_recognition() {
    local root=$1 target=$2 key prior=$job/needed shared=$job/shared report=$1/canonical/report.json
    joint guard "$report" "$(label "$cases/canonical.json" /pin)" >/dev/null
    prepare_canonical "$root" "$root/canonical"
    project "$report" /inputs >"$job/previous"
    cmp "$job/previous" "$job/canonical/inputs"
    cold_archive "$root/cold/report.json" "$job/cold"
    joint merge "$job/canonical/all" "$job/cold/source" >"$shared"
    closure "$shared" LoanCanonicalControls LoanFrameTyped >"$prior"
    for key in frames rules recognize; do
        mkdir "$job/$key"
        recognition_stage "$key" "$root" "$prior" "$job/$key"
        # A new module must not shadow an unused cold parent either.
        extend "$shared" "$job/$key/source" >"$job/expanded"
        mv "$job/expanded" "$shared"
        if [[ $key == "$target" ]]; then return 0; fi
        loan archive "$cases/$key.json" "$job/$key/inputs" "$root/canonical-$key/report.json" >/dev/null
        prior=$job/$key/all
    done
    fail 'Unknown recognition stage'
}

run_dependencies() {
    joint_lean "$tree" --stdin <"$1/scan" | tee "$1/dependencies"
    cp "$1/vm" "$tree/$2"
}

run_recognition() {
    local key=$1 out=$2 root=$3 plan=$cases/$1.json file main
    local fields=(json inputs "$out/inputs" json reports "$out/logs" lines assumptions "$out/assumptions")
    local paths=()
    if [[ $key != frames ]]; then
        main=$(label "$plan" /main)
        run_dependencies "$out" "$main"
        for file in "${recognition_files[@]}"; do
            if [[ $key == recognize ]]; then
                mkdir -p "$tree/${file%/*}"
                cp "$root/$file" "$tree/$file"
                joint guard "$tree/$file" "$(label "$out/core" "/${file//\//~1}")" >/dev/null
                paths+=("$tree/$file")
            else
                paths+=("$root/$file")
            fi
        done
        joint_lean "$tree" --run "$main" "${paths[@]}" >"$out/executed"
        fields+=(lines dependencies "$out/dependencies" lines vm "$out/executed")
    fi
    save_record "${fields[@]}" >"$out/report"
    loan record "$plan" "$out/inputs" "$out/report" >/dev/null
}

canonical_compare() {
    local folder=$1 out=$2 execution=$3
    check_compare "$folder/rust.json" "$execution" "$(label "$cases/canonical.json" /trace)" "$out/checked"
    record json inputs "$out/inputs" json comparison "$out/checked.comparison" \
        json mutations "$out/checked.mutations" >"$out/expected"
}

run_canonical() {
    local folder=$1 out=$2 main
    main=$(label "$cases/canonical.json" /main)
    run_dependencies "$out" "$main"
    joint_lean "$tree" --run "$main" "$folder/release/core.json" >"$out/executions"
    canonical_compare "$folder" "$out" "$out/executions"
    record json logs "$out/logs" lines assumptions "$out/assumptions" lines dependencies "$out/dependencies" >"$out/logs-record"
    extend "$out/expected" "$out/logs-record" >"$out/record"
    pretty "$out/record" >"$out/report"
    loan counter_record "$cases/canonical.json" "$out/expected" "$out/report" >/dev/null
    publish "$out/executions" "$tree/executions.jsonl"
}
