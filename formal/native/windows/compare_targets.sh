#!/bin/sh
# Compare both Windows entry reports and their linked schedule proofs. The
# archives supply observations only. Every proof source is generated again
# from this checkout before it is compared.
# The options function assigns the opt_ and has_ variables.
# shellcheck disable=SC2016,SC2154
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
. "$win/host/receipt.sh"
. "$win/host/approval.sh"
. "$win/host/bundles.sh"
. "$win/host/entries.sh"
. "$win/host/schedules.sh"
. "$win/host/reader.sh"

# check_proofs KIND FIELDS [JQ OPTION...] checks reports against the module
# inventory derived from this checkout.
check_proofs() {
    kind=$1 fields=$2
    shift 2
    encode -n --arg kind "$kind" "$@" "{mode:\"proofs\",kind:\$kind}+($fields)" >"$work/proofs.request"
    agree "invalid Windows $kind proof report" report_checks "$work/proofs.request" "$win" \
        "$root/formal/lean/audit/NativeProof/CoreJson.lean"
}
comparison() {
    mode=$1
    shift
    agree "invalid Windows $mode comparison" comparison "$mode" "$@"
}

# read_report OUTPUT DIRECTORY writes the canonical report and, separately,
# the digest of its archived bytes.
read_report() {
    printf '{"mode":"archive"}' >"$1.request"
    check "$1.result" report_checks "$1.request" "$root/formal/lean/lean-toolchain" "$2"
    head -n 1 "$1.result" | tr -d '\n' >"$1.digest"
    tail -n +2 "$1.result" >"$1"
    rm "$1.result" "$1.request"
}

# check_source DIRECTORY MODULE EXPECTED [MESSAGE] compares complete bytes.
check_source() {
    source_label=${4:-unexpected generated proof source for $2}
    present "$1/$2.lean"
    if ! attempt "$work/same" comparison source "$1/$2.lean" "$3" || [ "$(cat "$work/same")" != ok ]; then
        if ! $brief && [ -f "$work/same.log" ]; then cat "$work/same.log" >&2; fi
        die "$source_label"
    fi
}
# check_sources DIRECTORY JOBS compares each [module, source, expected] row.
# A null source names a file of this checkout, which the archive reader has
# already compared.
check_sources() {
    while IFS= read -r row <&5; do
        printf '%s' "$row" >"$work/row"
        if jq -e '.[1]!=null' "$work/row" >/dev/null; then
            source_module=$(jq -r '.[0]' "$work/row")
            case $source_module in ''|*[!A-Za-z0-9_]*) die "invalid proof module $source_module" ;; esac
            jq -j '.[1]' "$work/row" >"$work/expected"
            check_source "$1" "$source_module" "$work/expected"
        fi
    done 5<"$2"
}

# check_entries DIRECTORY ARCH REPORT IMAGES recovers each complete PE
# literal, including trailing zeros, and regenerates the entry theorems.
check_entries() {
    mkdir "$4"
    jq -e '.mutations|type=="boolean"' "$3" >/dev/null || die 'invalid Windows entries proof report'
    mutations=$(jq .mutations "$3")
    jq -c .entries "$3" >"$work/entries.json"
    for name in $fixtures; do
        jq -c --arg name "$name" '.[$name]' "$work/entries.json" >"$work/entry"
        source_path=$1/$(title "$name").lean
        present "$source_path"
        encode --arg arch "$2" '{mode:"program",arch:$arch,artifact}' "$work/entry" >"$work/recover"
        check_as "wrong PE declaration or bytes in $source_path" "$4/$name.exe" report_checks "$work/recover" "$source_path"
        rm -f "$4/$name.exe.log"
        jq -j .stdout_hex "$work/entry" | xxd -r -p >"$work/stdout"
        entry_proof "$work/expected" "$2" "$4/$name.exe" "$name" "$work/stdout" "$(jq -c .exit_status "$work/entry")" "$mutations"
        check_source "$1" "$(title "$name")" "$work/expected" \
            "entry theorems differ from the reported observations for $name"
    done
    first=0
    while [ "$first" -lt 256 ]; do
        byte_block "$work/expected" "$first"
        check_source "$1" "Bytes$first" "$work/expected"
        first=$((first+block_size))
    done
    stream_proof "$work/expected"
    check_source "$1" Stream "$work/expected"
    output_controls "$work/expected" "$2" "$4" "$work/entries.json"
    check_source "$1" OutputTests "$work/expected"
}

# check_table DIRECTORY ARCH KIND PLAN CASE ENTRY recovers the witnesses and
# compares the complete range proofs and their union.
check_table() {
    encode --arg arch "$2" --arg case "$5" --slurpfile entry "$6" \
        '{mode:"table",module:.modules[$case],arch:$arch,artifact:$entry[0].artifact,size:$entry[0].frames,width:.part}' \
        "$4" >"$work/table.request"
    check "$work/table" report_checks "$work/table.request" "$1"
    encode --slurpfile entry "$6" '{rows:.links,frames:$entry[0].frames,responses:$entry[0].responses}' \
        "$work/table" >"$work/responses"
    comparison responses "$work/responses"
    schedule "$work/waves" audit \
        '{kind:$kind,arch:$arch,case:$case,entry:$entry[0],binary:$table[0].binary,frames:$table[0].frames,links:$table[0].links}' \
        --arg kind "$3" --arg arch "$2" --arg case "$5" --slurpfile entry "$6" --slurpfile table "$work/table"
    jq -c '.[][]' "$work/waves" >"$work/rows"
    check_sources "$1" "$work/rows"
}

# check_controls DIRECTORY ARCH IMAGES REPORT KIND PLAN
check_controls() {
    jq -c .entries "$4" >"$work/schedule-entries"
    jq -r 'keys_unsorted[]' "$work/schedule-entries" >"$work/cases"
    : >"$work/graph.rows"
    while IFS= read -r trace <&6; do
        jq -c --arg name "$trace" '.[$name]' "$work/schedule-entries" >"$work/schedule-entry"
        prefixed "invalid table for $trace: " check_table "$1" "$2" "$5" "$6" "$trace" "$work/schedule-entry"
        jq -ac --arg name "$trace" '{($name):[.frames,.links]}' "$work/table" >>"$work/graph.rows"
    done 6<"$work/cases"
    schedule_images "$work/binaries" "$6" "$3"
    schedule "$work/generated" reconstruct '{arch:$arch,kind:$kind,images:$images[0],entries:$entries[0]}' \
        --arg arch "$2" --arg kind "$5" --slurpfile images "$work/binaries" --slurpfile entries "$work/schedule-entries"
    jq -j .main "$work/generated" >"$work/expected"
    check_source "$1" "$(jq -r .generator "$6")" "$work/expected"
    if [ "$5" = writes ]; then
        jq -c '(.outputs[],.mixed[])' "$work/generated" >"$work/rows"
    else
        object "$work/graphs" "$work/graph.rows"
        schedule_controls "$work/waves" "$2" "$3" "$work/graphs"
        jq -c '.[][]' "$work/waves" >"$work/rows"
    fi
    check_sources "$1" "$work/rows"
}

# check_bindings INPUTS ARCH REPORT rebinds every proof to the producer's
# bytes and its accepted verifier record.
check_bindings() {
    fixture_counts >"$work/counts"
    : >"$work/accepted.rows"
    while read -r name count <&4; do
        bind_release bind "$work/bound" "$name" "$count" "$2" "$1/$name.exe" "$1/$name.ofuda" "$1/$name.json"
        jq -c --arg name "$name" --slurpfile verdict "$1/$name.json" \
            '{($name):{core:.[0],toolchain:.[1],ofuda:$verdict[0].ofuda,artifact:$verdict[0].artifact}}' \
            "$work/bound" >>"$work/accepted.rows"
    done 4<"$work/counts"
    object "$work/accepted" "$work/accepted.rows"
    encode --arg arch "$2" --slurpfile accepted "$work/accepted" \
        '{arch:$arch,entries,accepted:$accepted[0]}' "$3" >"$work/bindings"
    comparison bindings "$work/bindings"
}

# check_archive DIRECTORY ARCH REPORT PEER checks one complete archive.
# REPORT.writes and REPORT.diagnostics receive its schedule reports and
# REPORT.cores the exact Core bytes that both targets must share.
check_archive() {
    present "$1/pair.status"
    printf '{"mode":"statuses"}' >"$work/statuses.request"
    agree 'invalid Windows statuses comparison result' report_checks "$work/statuses.request" "$1/pair.status"
    check_entries "$1" "$2" "$3" "$3.images"
    for schedule_kind in writes diagnostics; do
        read_report "$3.$schedule_kind" "$1/$schedule_kind"
        schedule "$work/$schedule_kind.plan" plan '{kind:$kind}' --arg kind "$schedule_kind"
        core_plan "$work/$schedule_kind.core" "$(model_kind "$schedule_kind")"
        check_proofs "$schedule_kind" '{digest:$digest,parent:$parent[0],report:$report[0],plan:$plan[0],core:$core[0]}' \
            --rawfile digest "$3.digest" --slurpfile parent "$3" --slurpfile report "$3.$schedule_kind" \
            --slurpfile plan "$work/$schedule_kind.plan" --slurpfile core "$work/$schedule_kind.core"
        check_controls "$1/$schedule_kind" "$2" "$3.images" "$3.$schedule_kind" "$schedule_kind" "$work/$schedule_kind.plan"
    done
    encode .entries "$3" >"$work/entries.json"
    core_links check "$1" "$work/entries.json" "$4" >"$3.cores"
}

# check_pair X86_64 AARCH64
check_pair() {
    fixture_counts | jq -cRn '[inputs|split(" ")|[.[0],(.[1]|tonumber)]]' >"$work/fixtures"
    check_proofs entries '{fixtures:$fixtures[0],inputs:$inputs,model:($model|split(" ")),
            read_model:($read_model|split(" ")),read_cases:($read_cases|split(" ")),block:$block,left:$left[0],right:$right[0]}' \
        --slurpfile fixtures "$work/fixtures" --argjson inputs "$pair_inputs" --arg model "$model" \
        --arg read_model "$read_model" --arg read_cases "$read_cases" --argjson block "$block_size" \
        --slurpfile left "$1" --slurpfile right "$2"
    encode -n --slurpfile left "$1" --slurpfile right "$2" \
        '{x86_64:$left[0].provenance,aarch64:$right[0].provenance}' >"$work/origins"
    comparison origins "$work/origins"
}

# qualification_inputs DIRECTORY checks the four attested groups of both
# targets, their fixture reviews and any independent operator approvals.
qualification_inputs() {
    if $has_unsigned; then signed=false; else signed=true; fi
    : >"$work/manifests.rows"
    : >"$work/sources.rows"
    for arch in x86_64 aarch64; do
        : >"$work/claims.rows"
        for group in inputs reader reviewed provider; do
            directory=$1/$group/$arch
            producer "$work/$group.$arch.origin" "$directory" "$arch"
            if $signed; then
                jq -c --arg key "$group/$arch" '{($key):.manifest_sha256}' "$work/$group.$arch.origin" >>"$work/manifests.rows"
            fi
            case $group in inputs|reader) continue ;; esac
            check_group "$directory" "$arch" "$group" "$signed" "$has_operator_env" "$work/$group.$arch"
            group_names "$group" >"$work/names"
            while IFS= read -r name <&4; do
                source_claims "$work/claim" "$work/$group.$arch" "$name" "$1/inputs/$arch"
                jq -c --arg name "$name" '{($name):.}' "$work/claim" >>"$work/claims.rows"
            done 4<"$work/names"
        done
        jq -cs --arg arch "$arch" '{($arch):add}' "$work/claims.rows" >>"$work/sources.rows"
    done
    object "$work/manifests" "$work/manifests.rows"
    object "$work/sources" "$work/sources.rows"
}

# proof_claims INPUTS PROOFS submits only the conclusions of the already
# checked proof archives.
proof_claims() {
    release_counts | counts_json >"$work/release-counts"
    fixture_counts | counts_json >"$work/fixture-counts"
    printf null >"$work/peer"
    : >"$work/proofs.rows"
    for arch in x86_64 aarch64; do
        report=$work/report.$arch origin=$work/inputs.$arch.origin
        read_report "$report" "$2/$arch"
        encode -n --arg arch "$arch" --slurpfile origin "$origin" --slurpfile fixtures "$work/fixture-counts" \
            --slurpfile counts "$work/release-counts" \
            '{arch:$arch,origin:$origin[0],fixtures:$fixtures[0],counts:$counts[0],console:($fixtures[0]|keys)}' \
            >"$work/inventory"
        encode . "$report" >"$work/observed"
        check "$work/inventory.ok" qualification inputs "$work/inventory" "$work/observed"
        check_inventory "$1/$arch" "$has_unsigned"
        check_bindings "$1/$arch" "$arch" "$report"
        check_archive "$2/$arch" "$arch" "$report" "$work/peer"
        cp "$report.cores" "$work/peer"
        encode -n --slurpfile entries "$report" --rawfile entries_digest "$report.digest" \
            --slurpfile writes "$report.writes" --rawfile writes_digest "$report.writes.digest" \
            --slurpfile diagnostics "$report.diagnostics" --rawfile diagnostics_digest "$report.diagnostics.digest" \
            '{entries:[$entries[0],$entries_digest],writes:[$writes[0],$writes_digest],
              diagnostics:[$diagnostics[0],$diagnostics_digest]}' >"$work/observations"
        check "$work/claim" qualification proofs "$work/observations"
        jq -c --arg arch "$arch" '{($arch):.}' "$work/claim" >>"$work/proofs.rows"
    done
    check_pair "$work/report.x86_64" "$work/report.aarch64"
    object "$work/proof-claims" "$work/proofs.rows"
}

# reader_claims INPUTS PROOFS regenerates the two-read regression of each
# target from its verified release and compares the shared Core.
reader_claims() {
    : >"$work/reader.rows"
    for arch in x86_64 aarch64; do
        report=$work/report.$arch origin=$work/reader.$arch.origin archive=$2/$arch/reader
        if $has_unsigned; then layout=inputs; else layout=signed; fi
        reader_binding "$work/reader-entry" "$1/$arch" "$arch" "$layout"
        check "$work/reader-core.$arch" reader_plans core "$archive"
        reader_archive "$work/reader-digest" check "$archive" "$arch" "$1/$arch/escape.exe" "$work/reader-core.$arch" \
            "$work/reader-entry" "$origin" "$(jq -r .entries.octet.toolchain "$report")"
        jq -c --arg arch "$arch" --rawfile digest "$work/reader-digest" '{($arch):[.goals,$digest]}' \
            "$work/reader-entry" >>"$work/reader.rows"
    done
    object "$work/reader-observations" "$work/reader.rows"
    encode . "$work/reader-observations" >"$work/reader-request"
    check "$work/reader-claims" qualification reader "$work/reader-request" \
        "$work/reader-core.x86_64" "$work/reader-core.aarch64"
}

qualify() {
    usage="usage: $program --qualify --inputs DIRECTORY --proofs DIRECTORY [--operator-env]
       [--delegated-review SHA256] [--output FILE | --verify FILE] [--unsigned | --run-id ID --attempt N --commit SHA]"
    options "--inputs --proofs --delegated-review --output --verify $producer_options" "--operator-env $producer_flags" "$@"
    if $has_output && $has_verify; then refuse_usage 'argument --verify: not allowed with argument --output'; fi
    expect '' --inputs --proofs
    check_producer_options "$opt_inputs"
    if $has_unsigned && { $has_output || $has_verify || $has_operator_env || $has_delegated_review; }; then
        refuse_usage 'unsigned comparisons cannot produce or verify a qualification'
    fi
    if $has_verify && [ "${opt_verify##*/}" != windows-qualification.json ]; then
        refuse_usage 'expected windows-qualification.json'
    fi
    if $has_delegated_review; then check_delegation "$opt_delegated_review"; fi
    qualification_inputs "$opt_inputs"
    proof_claims "$opt_inputs/inputs" "$opt_proofs"
    reader_claims "$opt_inputs/reader" "$opt_proofs"
    encode -n --argjson unsigned "$has_unsigned" --argjson operator "$has_operator_env" \
        --arg run_id "$opt_run_id" --arg attempt "$opt_attempt" --arg commit "$opt_commit" \
        --argjson delegated "$has_delegated_review" --arg review "$opt_delegated_review" \
        --slurpfile manifests "$work/manifests" --slurpfile sources "$work/sources" \
        --slurpfile counts "$work/release-counts" --slurpfile proofs "$work/proof-claims" \
        --slurpfile reader "$work/reader-claims" \
        '{run_id:(if $unsigned then null else $run_id end),attempt:(if $unsigned then null else $attempt end),
          commit:(if $unsigned then null else $commit end),unsigned:$unsigned,operator:$operator,
          delegated_review:(if $delegated then $review else null end),manifests:$manifests[0],
          sources:$sources[0],counts:$counts[0],proofs:$proofs[0],reader:$reader[0]}' >"$work/request"
    if $has_output; then
        check "$work/body" qualification publish "$work/request" "$opt_output"
    else
        check "$work/body" qualification report "$work/request"
    fi
    if $has_verify; then verify_attestation "$work/attested" "$opt_verify" "$work/body"; fi
    jq -r --argjson console "$(fixture_counts | wc -l)" \
        '"Both targets agree on \(.entries|length) \(.review) reviews, \(.goals) goals and \($console) certified console translations plus the unreviewed reader regression"' \
        "$work/body"
}

if [ "${1:-}" = --qualify ]; then
    shift
    qualify "$@"
    finished=yes
    exit 0
fi
usage="usage: $program REPORTS [--inputs DIRECTORY [--unsigned | --run-id ID --attempt N --commit SHA]]
       $program --qualify --inputs DIRECTORY --proofs DIRECTORY [OPTION...]"
options "--inputs $producer_options" "$producer_flags" "$@"
expect reports
if $has_inputs; then check_producer_options "$opt_inputs"; else check_producer_options ''; fi
printf null >"$work/peer"
for arch in x86_64 aarch64; do
    report=$work/report.$arch
    read_report "$report" "$argument_1/$arch"
    if $has_inputs; then
        mkdir "$work/inputs.$arch"
        cp -RP "$opt_inputs/$arch/." "$work/inputs.$arch/"
        check_producer "$work/origin" "$work/inputs.$arch" "$arch"
        jq -e --slurpfile origin "$work/origin" '.provenance==$origin[0]' "$report" >/dev/null ||
            die "wrong Windows producer for $arch"
        check_bindings "$work/inputs.$arch" "$arch" "$report"
    fi
    check_archive "$argument_1/$arch" "$arch" "$report" "$work/peer"
    cp "$report.cores" "$work/peer"
done
check_pair "$work/report.x86_64" "$work/report.aarch64"
printf 'Both Windows targets agree on %s Core identities and observations, %s writers, %s diagnostics and %s Core equivalence proofs\n' \
    "$(($(fixture_counts | wc -l)))" "$(jq '.cases|length' "$work/writes.plan")" \
    "$(jq '.cases|length' "$work/diagnostics.plan")" "$(($(fixture_counts | wc -l)))"
finished=yes
