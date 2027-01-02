#!/usr/bin/env bash
# Regenerate an instance, check an archive, or run the complete source
# and evidence replay with a frozen profile-3 compiler.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
source "$here/data_replay.sh"
source "$here/data_capture.sh"
source "$here/data_releases.sh"
source "$here/data_controls.sh"

usage() {
    echo 'Usage: bash data_cert.sh (--data DIR | --archive DIR | --work NEW_DIR)'
    echo '  [--historical-kernel] [--source DIR] [--tools DIR] [--jobs 1..4]'
}
bad() { usage >&2; exit 2; }
mode='' work='' compiler='' jobs=2 source_root=$root fresh=0
historical_kernel=0
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --historical-kernel) historical_kernel=1; shift; continue ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --work|--data|--archive)
            [[ ! $mode ]] || bad
            mode=$1 work=$2 ;;
        --source) source_root=$2 ;;
        --tools) compiler=$2 ;;
        --jobs) jobs=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $mode && $jobs == [1-4] ]] || bad
if [[ $mode == --work ]]; then
    fresh=1
    mkdir "$work"
fi
work=$(cd "$work" && pwd -P)
archive=$work/generated
tree=$work/lean
job=$(mktemp -d "${TMPDIR:-/tmp}/cert-proof.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
data_init
S1_PRODUCT=${S1_PRODUCT:-$(build s1_product)}
proofs=$native/s1_product/templates
published=7013f4fc50477bf059a8e1580c290368852d004ecd16e5a690200cc5077a3b05
plan=$templates/cert.json
controls=$templates/controls.json
if [[ $mode == --data ]]; then
    mkdir "$job/steps"
    observe_archive "$archive" steps "$job/steps"
    steps_sources
    for module in DataCertSteps DataCertCalls DataCertMoves; do
        cp "$job/modules/$module.lean" "$here/$module.lean"
    done
    exit 0
fi

source_root=$(cd "$source_root" && pwd -P)
RAW_RUNS=${RAW_RUNS:-$(build raw_runs)}
if [[ $fresh == 1 ]]; then
    capture_data
else
    "$S1_DATA" pinned "$plan" "$work/report.json" >/dev/null
    source_inventory "$source_root" "$archive/toolchain.json" "$job/compiler"
    "$S1_DATA" snapshot "$archive" >"$job/before"
fi

collect_cert() {
    local folder=$1
    mkdir "$folder/staged"
    "$S1_DATA" roots "$plan" >"$folder/roots"
    stage_checker_sources "$folder/staged"
    "$S1_PACKAGE" collect "$folder/roots" "$here" "$folder/staged" >"$folder/list"
    "$S1_DATA" modules "$folder/staged" "$folder/list" >"$folder/all"
    "$S1_PACKAGE" digests "$folder/all" >"$folder/digests"
    cp "$here/DataCertVM.lean" "$folder/"
    git -C "$root" --no-replace-objects show \
        "$historical:formal/lean/audit/S1/data_cert.py" \
        >"$folder/historical"
    # Hash the current generator files in order. For the published corpus
    # stream the fixed historical object directly into the Makoto reader.
    if [[ $fresh == 1 ]]; then
        (cd "$here/observers" && cat build.sh programs.txt programs.mkt s1_build.mkt \
            s1_random.mkt s1_owners.mkt s1_speech.mkt s1_set.mkt s1_lines.mkt s1_rows.mkt) >"$folder/generator"
        "$S1_DATA" inputs "$folder" "$plan" >"$folder/inputs"
    else
        git -C "$root" --no-replace-objects cat-file blob "$published:formal/lean/audit/S1/data_goal.rs" |
            "$S1_DATA" published-inputs "$folder" "$plan" >"$folder/inputs"
    fi
}

replay_cert() {
    local modules=$1 log=$2
    mkdir "$job/$log-logs"
    "$S1_PACKAGE" incremental "$job/$modules" "$tree" >"$job/$log-logs/layers"
    sh "$pkg/replay.sh" "$tree" "$job/$log-logs" "$jobs" --modules-only
    "$S1_PACKAGE" transcript "$job/$modules" "$tree" "$job/$log-logs" >"$job/$log"
}

replay_release() {
    local name=$1
    shift
    exercise_data release "$archive/$name" "$@" >"$job/$name/observed" ||
        { tail -c 3000 "$job/$name/observed" >&2; return 1; }
    cmp "$job/$name/want" "$job/$name/observed"
}

for name in steps product chain; do
    [[ -f $archive/$name/ofuda.json ]] || { echo "Missing release of $name" >&2; exit 1; }
done
observe_data
collect_cert "$job"
"$S1_DATA" snapshot "$archive" >"$job/files.json"
if [[ $fresh == 0 ]]; then cmp "$job/before" "$job/files.json"; fi
"$RAW_RUNS" "$archive/corpus" goals >"$job/stats"
"$S1_DATA" answers "$controls" >"$job/answers"
data_links
if [[ $fresh == 1 ]]; then
    echo 'Released steps product chain'
    mkdir "$tree"
    printf 'DataCertMatched DataCertMatched.lean\nDataCertEvidence DataCertEvidence.lean\n' >"$job/extra"
    "$S1_DATA" modules "$job/modules" "$job/extra" >"$job/made"
    replay_cert all replay
    replay_cert made instance
    "$S1_DATA" targets "$job" "$plan" >"$job/release-targets"
    printf 'DataCertAlone DataCertInstance' >"$job/top"
    printf 'DataCertMatched DataCertEvidence' >"$job/release-top"
    "$S1_CALLS" theorems "$job/top" "$job/names" "$job/targets" >"$job/check.lean"
    "$S1_CALLS" theorems "$job/release-top" "$job/release-top" "$job/release-targets" >"$job/release.lean"
    run_lean --stdin <"$job/check.lean" | tee "$job/audit"
    run_lean --stdin <"$job/release.lean" | tee -a "$job/audit"
    cp "$job/DataCertVM.lean" "$tree/"
    replay_release steps twice
    replay_release product product
    replay_release chain bump twice down
    exercise_data corpus "$archive/corpus" >"$job/corpus" ||
        { tail -c 3000 "$job/corpus" >&2; exit 1; }
    for label in OtherWeight SwappedFiles LongerFile OtherTerm; do evidence_control "$label"; done
    proof_controls
    "$S1_DATA" cert-report "$job" "$plan" >"$job/body"
    "$S1_PACKAGE" encode "$job/body" >"$work/report.json"
fi
"$S1_DATA" validate "$job" "$plan" "$work/report.json"
mkdir "$job/after"
source_inventory "$source_root" "$archive/toolchain.json" "$job/after/compiler"
collect_cert "$job/after"
cmp "$job/inputs" "$job/after/inputs"
"$S1_DATA" snapshot "$archive" >"$job/after/files.json"
cmp "$job/files.json" "$job/after/files.json"
"$S1_DATA" pinned "$plan" "$work/report.json"
if [[ $fresh == 0 ]]; then echo 'No Rust or Lean execution.'; fi
