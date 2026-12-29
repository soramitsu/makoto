#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/../../../native/s1_joint/replay.sh"
usage() {
    cat <<'USAGE'
Usage: bash loan_recognize.sh --bundle DIR --dispatch DIR
       [--canonical [--inputs DIR] | --frames | --rules]
       (--work NEW [--checked DIR ...] [--jobs 1|2] | --archive DIR)
       bash loan_recognize.sh --canonical --produce NEW --kamotsu FILE --observer FILE
       bash loan_recognize.sh --replay --bundle DIR --dispatch DIR [--drivers DIR]
         (--work DIR --out NEW | --archive DIR)
USAGE
}
jobs=1 canonical=0 frames=0 rules=0 replay=0
bundle='' dispatch='' archive='' work_option='' out_option='' produce='' inputs='' drivers='' observer='' kamotsu=''
loan_options 'bundle dispatch inputs kamotsu observer out drivers checked jobs archive work produce' \
    'canonical frames rules replay' "$@"
((canonical + frames + rules + replay <= 1)) || fail 'Choose one recognition stage'
((replay)) || [[ ! $out_option && ! $drivers ]] || fail '--out and --drivers require --replay'
((canonical)) || [[ ! $inputs && ! $produce && ! $kamotsu && ! $observer ]] || fail 'Production options require --canonical'
if [[ $produce ]]; then
    [[ ! $work_option && ! $archive && $kamotsu && $observer ]] || fail 'Supply only --produce with both frozen tools'
    require_new "$produce"
    release_observer=$observer
    loan_job
    mkdir "$produce"
    release_variant canonical "$produce/release" "$kamotsu" "$release_observer" "$produce/rust.json"
    canonical_release "$produce" "$out"
    joint lines "$job/refused" >"$out/rejected"
    project "$out/release" /refused >"$out/predicted"
    cmp "$out/rejected" "$out/predicted"
    cmp "$job/executed" "$out/traced"
    publish "$out/release" "$produce/release.json"
    cat "$out/release"
    exit
fi
[[ $bundle && $dispatch ]] || fail 'Supply --bundle and --dispatch'
if ((replay)); then
    (( ! ${#trusted[@]} )) || fail 'Replay takes no --checked objects'
    [[ ( $work_option && $out_option && ! $archive ) || ( ! $work_option && ! $out_option && $archive ) ]] ||
        fail 'Choose --archive or --work with --out'
    if [[ $out_option ]]; then require_new "$out_option"; fi
    loan_job
    replay_records "$(cd "$dispatch" && pwd -P)" "$(cd "${work_option:-$archive}" && pwd -P)" "$drivers" "$out_option"
    exit
fi
destination=$work_option
proof_output
[[ ! $archive || ! $inputs ]] || fail 'Offline mode reads only the archive'
dispatch=$(cd "$dispatch" && pwd -P)
loan_job
stage=recognize
if ((canonical)); then
    stage=canonical
    folder=$(cd "${archive:-${inputs:-$dispatch/canonical}}" && pwd -P)
    prepare_canonical "$dispatch" "$folder"
else
    if ((frames)); then stage=frames; elif ((rules)); then stage=rules; fi
    prepare_recognition "$dispatch" "$stage"
fi
out=$job/$stage
echo "Matched $(joint size "$out/prior" .) parent sources and $(joint size "$out/source" .) $stage modules."
if [[ $archive ]]; then
    if ((canonical)); then
        canonical_compare "$folder" "$out" "$archive/executions.jsonl"
        loan counter_archive "$cases/canonical.json" "$out/expected" "$archive/report.json" >/dev/null
    else
        loan archive "$cases/$stage.json" "$out/inputs" "$archive/report.json" >/dev/null
    fi
    echo "Matched $stage proof inputs and recorded checks. No Lean execution."
    exit
fi
tree=$(absolute "$destination")
if ((canonical)); then
    begin_proof "$out"
    run_canonical "$folder" "$out"
else
    begin_proof "$out" 1
    run_recognition "$stage" "$out" "$dispatch"
fi
publish "$out/report" "$tree/report.json"
echo "Wrote $tree/report.json"
