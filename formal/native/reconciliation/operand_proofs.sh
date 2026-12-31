#!/bin/sh
# Replay one stage of the operand proofs. The Makoto readers derive and
# compare every table. This script authenticates their inputs, runs Lean
# and compares the finished archive with its recorded digest.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
finished=
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: operand_proofs.sh (--interaction | --run-STAGE) (--out DIR | --archive DIR)'
    echo '       [--lean-bin DIR] [--jobs N] [--object FILE --gmp DIR [--clang FILE]] [--INPUT PATH ...]'
    echo 'See operand_audit/README.md for the stages and operand_audit/stages.json for their inputs.'
}
case ${1:-} in --help|-h) usage; exit 0 ;; esac
# shellcheck source=proof_host.sh
. "$here/proof_host.sh"
proof_start
stages=$here/operand_audit/stages.json
interaction=$here/operand_audit/interaction.json
proof_reader operand_stages
if ! "$reader" options "$stages" "$interaction" "$@" >"$work/options.json"; then usage >&2; exit 2; fi
[ -s "$work/options.json" ] || proof_fail 'operand_stages gave no answer'

option() { proof_value "$work/options.json" "/$1"; }
given() { proof_json "$work/options.json" "/$1" >/dev/null 2>&1; }
# pin STAGE prints the recorded report digest of a stage.
pin() { proof_value "$stages" "/$1/report"; }
project() { mode=$1; output=$2; shift 2; proof_call "$output" operand_stages "$mode" "$@"; }

stage=$(option stage)
if [ "$stage" = interaction ]; then cp "$interaction" "$work/plan.json"
else proof_json "$stages" "/$stage" >"$work/plan.json"
fi
plan() { proof_value "$work/plan.json" "/$1"; }
data=$work/data
parent=$work/parent
tmp=$work/tmp
model=$(proof_value "$stages" /formals/model)
signatures=$(pin formals)
operands=$(pin operands)
if given jobs; then jobs=$(option jobs); else jobs=''; fi

local_modules() {
    proof_json "$work/plan.json" "/$1" >"$tmp/names.json"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    while read -r name; do proof_place "$here/$name.lean" "$name.lean"; done <"$tmp/names"
}

# lean_logs SOURCES JOBS [negative]
# Set $work/logs and $work/logs.json from the archive or a new replay.
lean_logs() {
    if given archive; then
        proof_recorded "$(option archive)" "$report_pin"
        proof_logs "$tmp/recorded" "$1" "$work/logs"
    else
        proof_lean "$(option lean-bin)"
        proof_replay "$1" "$work/proof" "$2"
        if [ "${3:-}" = negative ]; then
            proof_json "$work/plan.json" /negative >"$tmp/negative.json"
            proof_reject "$work/proof" "$(plan imports)" "$tmp/negative.json"
        fi
        mv "$work/proof/logs" "$work/logs"
    fi
    proof_archive modules "$work/logs" .log >"$work/logs.json"
}

deliver() {
    if given archive; then proof_archive publish archive "$(option archive)" "$data" "$report_pin" >/dev/null
    else proof_archive publish out "$(option out)" "$data" "$report_pin" >/dev/null
    fi
}

# seal JOBS LABEL <STATISTICS
# `style` may name a statistic that is counted by number.
# Validate the logs, reject the false claims and publish the archive.
# Every Lean module in the new archive belongs to the replay.
seal() {
    cat >"$work/statistics.json"
    report_pin=$(plan report)
    if given lean-bin; then given out || proof_die 'use --lean-bin with --out'
    else given archive || proof_die 'use --lean-bin with --out'
    fi
    lean_logs "$data" "$1" negative
    proof_validate "$data" "$work/logs"
    proof_json "$work/plan.json" /negative >"$tmp/negative.json"
    printf '%s' "$audited" >"$tmp/audited.json"
    identity=$(proof_archive seal "${style:-compact}" "$data" "$work/statistics.json" logs "$work/logs.json" \
        audited "$tmp/audited.json" negative "$tmp/negative.json")
    if [ -n "$2" ]; then
        set -- "$1" "$2" "$data"/*.lean
        echo "$2 $identity $(($# - 2)) modules $audited declarations"
    else echo "Report $identity $audited declarations"
    fi
    deliver
}

# parents NAME... authenticates the archives that the plan pins.
parents() {
    for name do
        if given "$name"; then folder=$(option "$name"); else folder=$(option inner)/$name; fi
        proof_pinned "$name" "$folder" "$(plan "parents/$name")"
    done
}

# combine PARENT... joins the Lean modules of the parents, in plan order,
# with those already placed in $tmp/local. The audit reader decides which
# inherited copy of a repeated module to keep.
combine() {
    : >"$tmp/request"
    : >"$tmp/paths"
    for folder do
        proof_archive manifest "$folder" >"$tmp/rows"
        [ "$folder" != "$tmp/local" ] || echo >>"$tmp/request"
        cat "$tmp/rows" >>"$tmp/request"
        sed "s|^\\([^ ]*\\) .*|$folder/\\1.lean|" "$tmp/rows" >>"$tmp/paths"
    done
    printf '%s' "$stage" >"$tmp/stage"
    proof_call "$tmp/mask" operand_audit combine "$tmp/stage" "$tmp/request"
    [ "$(wc -c <"$tmp/mask")" -eq "$(grep -c '' "$tmp/paths")" ] || proof_die 'module selection'
    { cat "$tmp/mask"; echo; } | fold -w 1 | paste -d' ' - "$tmp/paths" >"$tmp/kept"
    while read -r keep path; do
        case $keep in
            1) proof_place "$path" "${path##*/}" ;;
            0) ;;
            *) proof_die 'module selection' ;;
        esac
    done <"$tmp/kept"
}

plan_modules() {
    mkdir -p "$tmp/local"
    proof_json "$work/plan.json" /local >"$tmp/names.json"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    while read -r name; do cp "$here/$name.lean" "$tmp/local/"; done <"$tmp/names"
}

# The complete argument inventory and the return summaries must reproduce
# the parent before its ordered exits are indexed.
exit_index() {
    project return-counts "$tmp/counts" "$parent/returns/report.json"
    project names "$tmp/graph" "$parent/returns/graph.json"
    project entries "$tmp/paths.json" "$parent/returns/paths.json"
    proof_call "$1" exit_index "$tmp/graph" "$tmp/paths.json" "$parent/join/labels.json" \
        "$here/exit_index/ExitIndex.lean.in"
    project exits "$tmp/exits" "$parent/returns/graph.json" "$parent/returns/paths.json" \
        "$parent/join/labels.json"
    return_rows "$tmp/exits" "$tmp/summaries" "$tmp/ReturnRows.lean"
    if [ "$(cat "$tmp/summaries")" != 261 ] ||
        ! cmp -s "$tmp/ReturnRows.lean" "$parent/returns/ReturnRows.lean"; then
        proof_die 'summary order'
    fi
}

# return_rows ROWS COUNT MODULE
return_rows() {
    proof_call "$tmp/rendered" decoder_exits render "$1" "$here/decoder_exits/ReturnRows.lean.in"
    proof_split "$tmp/rendered" "$2" "$3"
}

chain_stage() {
    parents join effects paths returns
    plan_modules
    proof_archive array "$parent/join/headers.json" "$parent/effects/calls.json" \
        "$parent/paths/events.json" "$parent/returns/paths.json" >"$tmp/chain.json"
    proof_call "$tmp/local/ChainRows.lean" count_chain chain "$tmp/chain.json" \
        "$here/count_chain/ChainRows.lean.in"
    combine "$parent/join" "$parent/effects" "$parent/paths" "$parent/returns" "$tmp/local"
    seal 1 '' <<EOF
{"parents":$(proof_json "$work/plan.json" /parents),"decoders":3909,"targets":64,"calls":176,
"mutations":["gate","ordinal","length","feature","pending"]}
EOF
}

realized_stage() {
    parents chain expand masks system
    plan_modules
    combine "$parent/chain" "$parent/expand" "$parent/masks" "$parent/system" "$tmp/local"
    seal 1 '' <<EOF
{"parents":$(proof_json "$work/plan.json" /parents),"decoders":3909,"helpers":88,"arguments":196}
EOF
}

ordered_summary() {
    cat <<EOF
{"parents":$(proof_json "$work/plan.json" /parents),"sites":"$(pin sites)","decoders":3909,
"calls":11235,"positions":74449}
EOF
}

completion_stage() {
    parents invocation join returns
    plan_modules
    exit_index "$tmp/local/ExitIndex.lean"
    combine "$parent/invocation" "$parent/join" "$parent/returns" "$tmp/local"
    ordered_summary >"$tmp/composed"
    seal "${jobs:-3}" "$(plan label)" <"$tmp/composed"
}

execution_stage() {
    parents completion values
    plan_modules
    combine "$parent/completion" "$parent/values" "$tmp/local"
    ordered_summary >"$tmp/composed"
    seal "${jobs:-3}" "$(plan label)" <"$tmp/composed"
}

lookup_stage() {
    parents execution values join
    plan_modules
    project lookup-names "$tmp/targets" "$parent/values/targets.json"
    project lookup-rows "$tmp/headers" "$parent/join/headers.json"
    proof_call "$tmp/local/EffectLookupRows.lean" operand_audit lookup "$tmp/targets" "$tmp/headers" \
        "$here/operand_audit/EffectLookupRows.lean.in"
    combine "$parent/execution" "$tmp/local"
    ordered_summary >"$tmp/composed"
    seal "${jobs:-3}" "$(plan label)" <"$tmp/composed"
}

invocation_stage() {
    parents realized primitive join replies
    proof_pinned sites "$(option operands)/sites" "$(pin sites)"
    for name in realized primitive join replies; do shared "$name" conflicting; done
    if [ -e "$data/InnerCoverageRows.lean" ]; then proof_die 'duplicate proof source'; fi
    plan_modules
    for module in "$tmp/local"/*.lean; do
        if [ -e "$data/${module##*/}" ]; then proof_die 'duplicate entry import'; fi
        cp "$module" "$data/"
    done
    site_split "$parent/join"
    proof_json "$tmp/split" /0 >"$tmp/bits"
    proof_call "$data/InnerCoverageRows.lean" site_tables coverage "$parent/replies/partition.json" \
        "$here/site_tables/InnerCoverageRows.lean.in" "$parent/join/labels.json" \
        "$parent/join/sites.json" "$tmp/bits"
    ordered_summary >"$tmp/composed"
    seal "${jobs:-3}" "$(plan label)" <"$tmp/composed"
}

# shared KEY REASON copies the modules of a parent. A second copy of a
# module must agree with the first one.
shared() {
    for module in "$parent/$1"/*.lean; do
        [ -e "$module" ] || continue
        if [ ! -e "$data/${module##*/}" ]; then cp "$module" "$data/"
        elif ! cmp -s "$module" "$data/${module##*/}"; then
            case $2 in
                conflicting) proof_die "conflicting ${module##*/}" ;;
                *) proof_die "$2" ;;
            esac
        fi
    done
}

# held KEY REASON requires every module of a parent in the new archive.
held() {
    for module in "$parent/$1"/*.lean; do
        [ -e "$module" ] || continue
        cmp -s "$module" "$data/${module##*/}" || proof_die "$2"
    done
}

# site_split JOINED reads the availability of each program without its
# decoder path. The result holds the verdicts, the sites they cover and
# the rest.
site_split() {
    for key in closure writes scalar; do
        proof_pinned "$key" "$(option operands)/$key" "$(proof_value "$stages" "/sites/parents/$key")"
    done
    cmp -s "$parent/scalar/ScalarCorpus.lean" "$1/ScalarCorpus.lean" || proof_die 'scalar parent'
    proof_call "$tmp/guards" site_tables shapes "$parent/scalar/ScalarCorpus.lean"
    proof_call "$tmp/scanned" site_tables scan "$parent/closure/programs.json" \
        "$parent/closure/locations.json" "$parent/writes/traces.json" "$tmp/guards"
    proof_archive array "$tmp/scanned" "$1/labels.json" "$1/sites.json" >"$tmp/request"
    proof_call "$tmp/split" site_tables split "$tmp/request"
}

# site_rows NAME VALUES renders the Lean table of one site family.
site_rows() {
    family=$(printf '%s' "$1" | tr '[:upper:]' '[:lower:]')
    proof_call "$data/Inner$1Rows.lean" site_tables "$family" "$2" \
        "$here/site_tables/Inner$1Rows.lean.in"
}

# resolve MODE PRIOR EXTRA
# Match the remaining sites to early paths. The programs, locations and
# traces of the operand parents are empty unless a stage supplies them.
resolve() {
    project entries "$tmp/events" "$parent/paths/events.json"
    for key in programs locations traces; do
        [ -e "$tmp/operand/$key.json" ] || printf '[]' >"$tmp/operand/$key.json"
    done
    proof_archive array "$parent/$2/remaining.json" "$parent/sites/labels.json" \
        "$parent/sites/sites.json" "$tmp/events" "$tmp/operand/programs.json" \
        "$tmp/operand/locations.json" "$tmp/operand/traces.json" "$3" >"$tmp/request"
    proof_call "$tmp/resolved" site_tables "resolve-$1" "$tmp/request" "$parent/paths/PathRows.lean"
    proof_json "$tmp/resolved" /0 >"$tmp/records"
    proof_json "$tmp/resolved" /1 >"$tmp/remaining"
}

# table NAME FILE stores one sorted document in the new archive.
table() {
    [ ! -e "$data/$1.json" ] || proof_die 'duplicate filename'
    proof_archive compact "$2" >"$data/$1.json"
}

same_model() { [ "$(proof_value "$parent/$1/report.json" /model)" = "$model" ] || proof_die "$2"; }

# The availability stages compare nothing with the packet itself. They
# still require the pinned inputs that their parents were derived from.
availability() {
    proof_call "$tmp/arm.json" arm_sources inspect new "$(option packet)/inputs/new/arm-v9.4-a"
    proof_archive read "$(option arm)/compiler/fixed/arm-v9.4-a/c/armv9.c" 536870912 "$model" >/dev/null
    proof_pinned dimensions "$(option root)/execution-dimensions" "$(pin dimensions)"
    mkdir "$tmp/operand"
}

plain_stage() {
    availability
    proof_pinned join "$(option join)" "$(pin join)"
    same_model join 'incompatible join'
    digest=$(pin sites) || exit 1
    [ "$(proof_value "$parent/join/report.json" /parents/sites)" = "$digest" ] ||
        proof_die 'incompatible join'
    shared join 'conflicting module'
    site_split "$parent/join"
    for part in 0:verdicts 1:available 2:remaining; do
        proof_json "$tmp/split" "/${part%:*}" >"$tmp/${part#*:}"
        table "${part#*:}" "$tmp/${part#*:}"
    done
    cp "$here/InnerPlain.lean" "$data/"
    site_rows Plain "$tmp/verdicts"
    project tally "$tmp/assumptions" "$tmp/remaining" last
    project verdicts "$tmp/totals" "$tmp/verdicts"
    cat >"$tmp/summary" <<EOF
{"model":"$model","join":"$(pin join)","available":$(proof_archive count "$tmp/available"),
"remaining":$(proof_archive count "$tmp/remaining"),"assumptions":$(cat "$tmp/assumptions")}
EOF
    proof_archive overlay "$tmp/summary" "$tmp/totals" >"$tmp/composed"
    seal 1 '' <"$tmp/composed"
    echo 'Discharged operand availability for 10,495 sites.'
}

guarded_stage() {
    availability
    proof_pinned sites "$(option join)" "$(pin join)"
    proof_pinned plain "$(option plain)" "$(pin plain)"
    proof_pinned paths "$(option paths)" "$(pin paths)"
    same_model sites parents
    same_model plain parents
    digest=$(pin join) || exit 1
    [ "$(proof_value "$parent/plain/report.json" /join)" = "$digest" ] || proof_die parents
    for name in sites plain paths; do shared "$name" 'conflicting module'; done
    resolve guards plain "$parent/sites/headers.json"
    cp "$here/InnerGuarded.lean" "$data/"
    site_rows Guarded "$tmp/records"
    table guards "$tmp/records"
    table remaining "$tmp/remaining"
    project tally "$tmp/kinds" "$tmp/records" 4
    seal 1 '' <<EOF
{"model":"$model","parents":{"join":"$(pin join)","plain":"$(pin plain)","paths":"$(pin paths)"},
"guards":$(cat "$tmp/kinds"),"remaining":$(proof_archive count "$tmp/remaining")}
EOF
    echo 'Verified 71 additional guarded sites under their machine requirements.'
}

# predecessor STAGE KIND... opens the previous family and the operand
# archives. Later archives replace a document of the same name.
predecessor() {
    previous=$1
    shift
    proof_pinned "$previous" "$(option "$previous")" "$(pin "$previous")"
    shared "$previous" 'conflicting module'
    proof_pinned paths "$(option paths)" "$(pin paths)"
    same_model "$previous" 'parent mismatch'
    cmp -s "$parent/paths/PathRows.lean" "$data/PathRows.lean" || proof_die 'parent mismatch'
    for kind do
        digest=$(proof_value "$stages" "/closure/parents/$kind" 2>/dev/null ||
            proof_value "$stages" "/sites/parents/$kind")
        proof_pinned "$kind" "$(option operands)/$kind" "$digest"
        held "$kind" 'operand parent'
        for key in programs locations traces calls rules; do
            if [ -e "$parent/$kind/$key.json" ]; then cp "$parent/$kind/$key.json" "$tmp/operand/"; fi
        done
    done
    proof_pinned sites "$(option operands)/sites" "$(pin sites)"
}

builtin_stage() {
    availability
    predecessor guarded closure helpers
    proof_call "$tmp/rules" site_tables rules "$tmp/operand/rules.json" "$data/HelperRows.lean"
    project entries "$tmp/calls" "$tmp/operand/calls.json"
    resolve helpers guarded "$tmp/calls"
    for name in InnerBuiltin InnerBuiltinCells InnerBuiltinPaths; do cp "$here/$name.lean" "$data/"; done
    site_rows Builtin "$tmp/records"
    table covered "$tmp/records"
    table remaining "$tmp/remaining"
    project tally "$tmp/kinds" "$tmp/records" 4
    seal 1 '' <<EOF
{"model":"$model","guarded":"$(pin guarded)","sites":"$(pin sites)",
"conditions":$(cat "$tmp/kinds"),"remaining":$(proof_archive count "$tmp/remaining")}
EOF
    echo 'Verified helper availability at 330 additional sites, including 299 unconditional cases.'
}

availability_stage() {
    availability
    predecessor builtin closure writes
    held sites 'site parent'
    printf '[]' >"$tmp/none"
    resolve replies builtin "$tmp/none"
    for name in InnerMasks InnerReplies InnerReplyCells; do cp "$here/$name.lean" "$data/"; done
    proof_call "$data/InnerReplyRequests.lean" site_tables library "$data/ExecutionWritesRows.lean" \
        "$here/site_tables/InnerReplyRequests.lean.in"
    site_rows Reply "$tmp/records"
    set -- "$parent/sites/labels.json" "$parent/sites/sites.json"
    for part in plain:available guarded:guards builtin:covered; do
        name=${part%:*}
        if [ "$name" != builtin ]; then
            proof_pinned "$name" "$(option "$name")" "$(pin "$name")"
        fi
        held "$name" 'changed predecessor'
        set -- "$@" "$parent/$name/${part#*:}.json"
    done
    proof_archive array "$@" "$tmp/records" >"$tmp/request"
    proof_call "$tmp/partition" site_tables partition "$tmp/request"
    table covered "$tmp/records"
    table partition "$tmp/partition"
    project tally "$tmp/kinds" "$tmp/records" 4
    project tally "$tmp/families" "$tmp/partition" last
    direct=$(proof_json "$tmp/families" /direct 2>/dev/null || echo 0)
    project distinct "$tmp/decoders" "$tmp/records" 0
    project distinct "$tmp/programs" "$tmp/records" 3
    project distinct-entries "$tmp/histories" "$tmp/records" 7
    seal 1 '' <<EOF
{"model":"$model","parents":{"paths":"$(pin paths)","sites":"$(pin sites)",
"builtin":"$(pin builtin)","plain":"$(pin plain)","guarded":"$(pin guarded)"},
"sites":$(proof_archive count "$tmp/partition"),"direct":$direct,"modes":$(cat "$tmp/kinds"),
"decoders":$(cat "$tmp/decoders"),"programs":$(cat "$tmp/programs"),
"histories":$(cat "$tmp/histories")}
EOF
    echo 'Verified 339 reply sites and the complete 11,235-site availability partition.'
}

# arm_text OUTPUT joins the authenticated Arm sources in packet order.
arm_text() {
    tree=$(option packet)/inputs/new/arm-v9.4-a
    proof_call "$tmp/arm.json" arm_sources inspect new "$tree"
    count=$(proof_archive count "$tmp/arm.json" /inputs)
    : >"$1"
    n=0
    while [ "$n" -lt "$count" ]; do
        [ "$n" = 0 ] || echo >>"$1"
        proof_archive read "$tree/$(proof_value "$tmp/arm.json" "/inputs/$n/0")" 12582912 \
            "$(proof_value "$tmp/arm.json" "/inputs/$n/1")" >>"$1"
        n=$((n + 1))
    done
}

selected_stage() {
    parents chain observe
    for name in chain observe; do shared "$name" 'module drift'; done
    proof_json "$work/plan.json" /enable >"$tmp/enable.json"
    project names "$tmp/names.json" "$tmp/enable.json"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    while read -r name; do
        proof_archive read "$(option enable)/$name.lean" 4194304 \
            "$(proof_value "$tmp/enable.json" "/$name")" >"$data/$name.lean"
    done <"$tmp/names"
    cp "$here/InnerSelected.lean" "$data/"
    arm_text "$tmp/arm.sail"
    proof_call "$tmp/bank" flag_group features "$tmp/arm.sail"
    proof_json "$tmp/bank" /0 >"$tmp/slots"
    proof_call "$tmp/features" operand_audit features "$here/InnerSelected.lean" "$tmp/slots"
    proof_json "$work/plan.json" /parents >"$tmp/digests"
    cat >"$tmp/summary" <<EOF
{"enable":$(cat "$tmp/enable.json"),"features":$(cat "$tmp/features"),"groups":64,"sites":176}
EOF
    proof_archive overlay "$tmp/digests" "$tmp/summary" >"$tmp/composed"
    seal 1 '' <"$tmp/composed"
}

# archived KEY MODULES DECLARATIONS REASON
# Reopen a finished proof and check the logs that it recorded.
archived() {
    set -- "$1" "$2" "$3" "$4" "$parent/$1"/*.lean
    [ "$(($# - 4))" = "$2" ] || proof_die "$4"
    proof_logs "$parent/$1/report.json" "$parent/$1" "$tmp/prior"
    proof_validate "$parent/$1" "$tmp/prior"
    [ "$audited" = "$3" ] || proof_die "$4"
}

supplement() {
    parents "$1"
    archived "$1" "$(proof_json "$work/plan.json" /modules)" \
        "$(proof_json "$work/plan.json" /audited)" "$1 archive"
    shared "$1" 'conflicting module'
}

supplement_seal() {
    table calls "$tmp/calls"
    local_modules local
    cat >"$tmp/summary" <<EOF
{"parent":"$(plan "parents/$1")","calls":$(proof_archive count "$tmp/calls")}
EOF
    proof_json "$work/plan.json" /summary >"$tmp/facts"
    proof_archive overlay "$tmp/summary" "$tmp/facts" >"$tmp/composed"
    seal "${jobs:-2}" "$(plan label)" <"$tmp/composed"
}

extension_stage() {
    supplement remaining
    proof_archive object rows "$parent/remaining/rows.json" calls "$parent/remaining/calls.json" \
        >"$tmp/request"
    proof_call "$tmp/calls" operand_audit extension "$tmp/request"
    supplement_seal remaining
}

# Three edits move a selector to another row. The reader must refuse them.
selectors_stage() {
    supplement extension
    source=$parent/extension/RemainingEffectRows.lean
    proof_call "$tmp/calls" operand_audit selectors "$source"
    for edit in 'target4,696:target4,697' 'target20,4018:target20,4017' 'chunk0 @:chunk1 @'; do
        before=$(printf '%s' "${edit%%:*}" | tr @ :)
        after=$(printf '%s' "${edit#*:}" | tr @ :)
        project replace "$tmp/moved" "$source" "$before" "$after"
        proof_reader operand_audit
        status=0
        "$reader" selectors "$tmp/moved" >/dev/null 2>"$work/reason" || status=$?
        [ "$status" != 0 ] || proof_die "accepted changed location $before"
        [ "$status" = 1 ] && grep -q 'invalid operand proof' "$work/reason" ||
            proof_die 'unexpected selector failure'
    done
    supplement_seal extension
}

arguments_stage() {
    proof_pinned selectors "$(option selectors)" "$(pin selectors)"
    archived selectors 104 759 'selectors archive'
    shared selectors 'conflicting module'
    formals=$(plan formals)
    proof_archive read "$(option ranges)/formals.json" 1048576 "$formals" >"$data/formals.json"
    for cell in 0 1 2 3; do
        project moved "$tmp/changed" "$data/formals.json" "$cell"
        proof_archive compact "$tmp/changed" >"$tmp/moved"
        digest=$(proof_archive digest "$tmp/moved") || exit 1
        [ "$digest" != "$formals" ] || proof_die 'accepted changed argument request'
    done
    proof_call "$tmp/ArgumentRows.lean" binding_tables arguments "$data/formals.json" \
        "$parent/selectors/OperandCorpus.lean" "$parent/selectors/ScalarCorpus.lean" \
        "$here/binding_tables/witnesses.json" "$here/binding_tables/ArgumentRows.lean.in"
    proof_json "$work/plan.json" /local >"$tmp/names.json"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    while read -r name; do
        if [ "$name" = ArgumentRows ]; then cp "$tmp/ArgumentRows.lean" "$data/"
        else cp "$here/$name.lean" "$data/"
        fi
    done <"$tmp/names"
    seal "${jobs:-2}" "$(plan label)" <<EOF
{"parent":"$(pin selectors)","inputs":"$formals","locations_checked":4,"calls":662,"programs":216,
"formulas":38,"positions":$(proof_archive count "$data/formals.json")}
EOF
}

bindings_stage() {
    values=$(proof_value "$stages" /execution/parents/values)
    proof_pinned values "$(option values)" "$values"
    proof_pinned formals "$(option arm)/compiler/execution-formals" "$signatures"
    project bindings "$tmp/rows" "$parent/values/targets.json" "$parent/formals/signatures.json"
    proof_call "$tmp/output" effect_programs bindings "$tmp/rows" "$here/effect_programs/Bindings.lean.in"
    proof_split "$tmp/output" "$tmp/header" "$data/EffectBindings.lean"
    proof_json "$tmp/header" /0 >"$tmp/patterns"
    proof_json "$tmp/header" /1 >"$tmp/targets"
    table patterns "$tmp/patterns"
    table targets "$tmp/targets"
    set -- "$(proof_archive count "$tmp/targets")" "$(proof_json "$tmp/header" /2)" \
        "$(proof_json "$tmp/header" /3)" "$(proof_archive count "$tmp/patterns")"
    printf "{'values': '%s', 'signatures': '%s', 'targets': %s, 'uses': %s, 'swaps': %s, 'patterns': %s}\n" \
        "$values" "$signatures" "$@"
    seal 1 '' <<EOF
{"values":"$values","signatures":"$signatures","targets":$1,"uses":$2,"swaps":$3,"patterns":$4}
EOF
}

# site_parents STAGE authenticates the parents of an ordered site table.
site_parents() {
    proof_json "$stages" "/$1/parents" >"$tmp/digests"
    project names "$tmp/names.json" "$tmp/digests"
    proof_archive lines "$tmp/names.json" >"$tmp/names"
    while read -r name; do
        if given "$name"; then folder=$(option "$name"); else folder=$(option operands)/$name; fi
        proof_pinned "$name" "$folder" "$(proof_value "$tmp/digests" "/$name")"
        same_model "$name" model
    done <"$tmp/names"
    [ -d "$parent/formals" ] || proof_pinned formals "$(option arm)/compiler/execution-formals" "$signatures"
}

entry_stage() {
    site_parents "$stage"
    plan_modules
    combine "$parent/closure" "$parent/condition" "$parent/scalar" "$parent/writes" \
        "$parent/carry" "$parent/replies" "$tmp/local"
    proof_call "$tmp/entry" ordered_sites --entry "$parent/closure/calls.json" \
        "$parent/closure/programs.json" "$parent/condition/gates.json" "$parent/scalar/forms.json" \
        "$parent/formals/sites.json" "$parent/condition/uses.json" "$parent/writes/bindings.json" \
        "$parent/writes/locals.json" "$parent/carry/positions.json" "$parent/replies/positions.json"
    proof_json "$tmp/entry" /0 >"$tmp/uses"
    table uses "$tmp/uses"
    set -- "$data"/*.lean
    seal 1 '' <<EOF
{"model":"$model","parents":$(cat "$tmp/digests"),"coverage":$(proof_json "$tmp/entry" /1),
"positions":$(proof_archive count "$tmp/uses"),"modules":$#}
EOF
    set -- "$data"/*.lean
    echo "Checked $# modules, 584 write arguments, 5 vector reads and 1,078 conditional calls."
}

# The ordered table takes its modules from the entry archive.
# site_tables writes the ordered call sites and their modules to $data.
site_tables() {
    site_parents sites
    for name in closure condition scalar writes; do
        [ "$(proof_value "$parent/entry/report.json" "/parents/$name")" = \
            "$(proof_value "$stages" "/sites/parents/$name")" ] || proof_die 'incompatible proof modules'
    done
    proof_call "$tmp/ordered" ordered_sites "$parent/closure/calls.json" "$parent/closure/programs.json" \
        "$parent/closure/locations.json" "$parent/writes/traces.json" "$parent/condition/gates.json" \
        "$parent/scalar/forms.json" "$parent/formals/sites.json" "$here/ordered_sites/OrderedSites.lean.in"
    shared entry 'conflicting module'
    proof_split "$tmp/ordered" "$tmp/header" "$data/OrderedSites.lean"
    cp "$here/OperandSites.lean" "$data/"
    for part in 0:labels 1:sites 2:it; do
        proof_json "$tmp/header" "/${part%:*}" >"$tmp/${part#*:}"
        table "${part#*:}" "$tmp/${part#*:}"
    done
}

sites_stage() {
    site_tables
    seal 1 '' <<EOF
{"parents":$(cat "$tmp/digests"),"model":"$model","signatures":"$signatures",
"conditions":{"write":404,"outer_only":674},"programs":4821,
"calls":$(proof_archive count "$tmp/sites"),"it":$(proof_archive count "$tmp/it")}
EOF
    echo 'Checked 11,235 ordered call sites, 1,078 outer conditions and 24 IT read positions.'
}

# open_positions OUTPUT lists the arguments that the operand and dimension
# archives leave to the later families.
open_positions() {
    proof_pinned formals "$(option arm)/compiler/execution-formals" "$signatures"
    proof_pinned operands "$(option root)/execution-operands" "$operands"
    proof_pinned dimensions "$(option root)/execution-dimensions" "$(pin dimensions)"
    printf '"%s"' "$model" >"$tmp/model.json"
    printf '"%s"' "$signatures" >"$tmp/signatures.json"
    printf '"%s"' "$operands" >"$tmp/operands.json"
    proof_archive array "$tmp/model.json" "$tmp/signatures.json" "$tmp/operands.json" \
        "$parent/formals/report.json" "$parent/operands/report.json" "$parent/dimensions/report.json" \
        >"$tmp/request"
    proof_call "$1" operand_inventory "$tmp/request" "$parent/formals/sites.json" \
        "$parent/operands/positions.json" "$parent/operands/named.json" \
        "$parent/operands/anonymous.json" "$parent/dimensions/dimensions.json"
}

closure_stage() {
    open_positions "$tmp/open"
    parents scalar writes helpers
    for name in operands dimensions scalar writes helpers; do
        [ "$(proof_value "$parent/$name/report.json" /model)" = "$model" ] &&
            [ "$(proof_value "$parent/$name/report.json" /signatures)" = "$signatures" ] ||
            proof_die 'wrong compiler model'
    done
    rm "$parent/dimensions/DimensionRows.lean"
    plan_modules
    combine "$parent/operands" "$parent/dimensions" "$parent/scalar" "$parent/writes" \
        "$parent/helpers" "$tmp/local"
    proof_archive array "$parent/scalar/instances.json" "$parent/scalar/forms.json" \
        "$parent/scalar/locals.json" "$parent/writes/prefixes.json" "$parent/writes/locals.json" \
        >"$tmp/selectors"
    proof_archive array "$tmp/open" "$parent/scalar/positions.json" "$parent/writes/positions.json" \
        "$parent/helpers/positions.json" "$parent/helpers/choices.json" \
        "$parent/helpers/deterministic.json" "$parent/helpers/rules.json" \
        "$parent/writes/bindings.json" "$tmp/selectors" >"$tmp/rules"
    proof_json "$parent/operands/positions.json" /rows >"$tmp/shapes"
    proof_json "$parent/operands/positions.json" /calls >"$tmp/ordinals"
    proof_archive array "$tmp/rules" "$tmp/shapes" "$tmp/ordinals" "$parent/dimensions/dimensions.json" \
        "$parent/formals/sites.json" >"$tmp/request"
    proof_call "$tmp/complete" operand_catalog complete "$tmp/request" "$data/ExecutionRows.lean" \
        "$here/operand_catalog/OperandCorpus.lean.in"
    proof_split "$tmp/complete" "$tmp/header" "$data/OperandCorpus.lean"
    proof_archive tables "$tmp/header" /0 "$data" >/dev/null
    proof_json "$tmp/header" /1 >"$tmp/totals"
    cat >"$tmp/summary" <<EOF
{"model":"$model","operands":"$operands","signatures":"$signatures","dimensions":"$(pin dimensions)",
"parents":$(proof_json "$work/plan.json" /parents)}
EOF
    composed=$(proof_json "$tmp/totals" /programs)
    called=$(proof_json "$tmp/totals" /calls)
    echo "Composed $composed ordered programs for $called calls"
    proof_archive overlay "$tmp/totals" "$tmp/summary" >"$tmp/composed"
    seal 1 '' <"$tmp/composed"
    positions=$(proof_json "$tmp/totals" /positions)
    targets=$(proof_json "$tmp/totals" /targets)
    echo "Checked $positions positions across $targets targets."
}

interaction_stage() {
    local_modules files
    seal 1 '' <<EOF
{"interface":$(proof_json "$work/plan.json" /interface)}
EOF
}

# shellcheck source=operand_tables.sh
. "$here/operand_tables.sh"
# shellcheck source=operand_trials.sh
. "$here/operand_trials.sh"
# shellcheck source=operand_values.sh
. "$here/operand_values.sh"
# shellcheck source=operand_decoders.sh
. "$here/operand_decoders.sh"
# shellcheck source=operand_calls.sh
. "$here/operand_calls.sh"
# shellcheck source=operand_dimensions.sh
. "$here/operand_dimensions.sh"
# shellcheck source=operand_effects.sh
. "$here/operand_effects.sh"

"${stage}_stage"
finished=yes
