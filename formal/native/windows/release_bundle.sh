#!/bin/sh
# Collect reproducible releases and check their authenticated exports.
# The options function assigns the opt_ and has_ variables.
# shellcheck disable=SC2016,SC2154
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
. "$win/host/receipt.sh"
. "$win/host/approval.sh"
. "$win/host/bundles.sh"
# Supply the packet checker only subjects from verified fixture archives.
review_packet() {
    : >"$work/subjects"
    for group in reviewed provider; do
        if [ "$group" = reviewed ]; then directory=$opt_reviewed; else directory=$opt_provider; fi
        check_group "$directory" "$argument_1" "$group" false false "$work/$group"
        group_names "$group" | while IFS= read -r name; do echo "$group/$name"; done >>"$work/subjects"
    done
    if $has_export; then action=export directory=$opt_export; else action=check directory=$opt_check; fi
    set --
    while IFS= read -r row; do set -- "$@" "$work/$row.subject" "$work/$row.ofuda"; done <"$work/subjects"
    jq -acjSRn --arg root "$(host_path "$root")" --arg action "$action" --arg directory "$(host_path "$directory")" \
        '{root:$root,action:$action,directory:$directory,
          archives:([inputs|split("/")[1]]|to_entries|map({key:.value,value:.key})|from_entries)}' \
        "$work/subjects" >"$work/request"
    check "$work/packet" receipt_checks packet "$work/request" "$@"
    count=$(($(wc -l <"$work/subjects")))
    if $has_export; then
        echo "Prepared $count Windows specification reviews in $opt_export"
    else
        operator_inputs "$work/operator"
        while IFS= read -r row <&4; do
            approval_record "$work/record" "${row#*/}" "$work/$row.subject" "$work/operator"
        done 4<"$work/subjects"
        echo "Independent signature thresholds met for $count Windows specifications"
    fi
    echo 'Offline preflight only. Production requires native policy verification and attestation.'
}

case ${1:-} in
counts)
    release_counts | counts_json
    echo
    finished=yes
    exit 0 ;;
export)
    shift
    usage="usage: $program export DESTINATION PACKAGE GENERATION VERDICT [--subject FILE --signatures DIRECTORY] [--provider FILE]"
    options '--subject --signatures --provider' '' "$@"
    expect 'DESTINATION PACKAGE GENERATION VERDICT'
    [ "$has_subject" = "$has_signatures" ] || refuse_usage 'use --subject and --signatures together'
    if $has_provider; then present "$opt_provider"; fi
    export_release "$argument_1" "$argument_2" "$argument_3" "$argument_4" "$opt_subject" "$opt_signatures" "$opt_provider"
    finished=yes
    exit 0 ;;
packet)
    shift
    usage="usage: $program packet ARCH --reviewed DIRECTORY --provider DIRECTORY (--export DIRECTORY | --check DIRECTORY)"
    options '--reviewed --provider --export --check' '' "$@"
    require_arch
    if $has_export && $has_check; then refuse_usage 'argument --check: not allowed with argument --export'; fi
    expect arch --reviewed --provider
    if ! $has_export && ! $has_check; then refuse_usage 'one of the arguments --export --check is required'; fi
    prefixed 'Windows review preflight failed: ' review_packet
    finished=yes
    exit 0 ;;
esac
usage="usage: $program ARCH GROUP --inputs DIRECTORY [--operator-env] [--unsigned | --run-id ID --attempt N --commit SHA]"
options "--inputs $producer_options" "--operator-env $producer_flags" "$@"
require_arch
if [ "$arguments" -gt 1 ]; then require_group "$argument_2"; fi
expect 'arch group' --inputs
check_producer_options "$opt_inputs"
if ! $has_unsigned; then verify_inputs "$work/origin" "$opt_inputs" "$argument_1"; fi
if $has_unsigned; then signed=false; else signed=true; fi
check_group "$opt_inputs" "$argument_1" "$argument_2" "$signed" "$has_operator_env" "$work/group"
finished=yes
