#!/bin/sh
# Check the pinned contributor scope of the Windows reviews. The other two
# commands serve the release scripts on a native Windows host.
# shellcheck disable=SC2154
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
. "$win/host/receipt.sh"
. "$win/host/approval.sh"
usage="usage: $program [scope]
       $program materialize DIRECTORY
       $program record NAME SUBJECT"
command=${1:-scope}
if [ "$#" -gt 0 ]; then shift; fi
options '' '' "$@"
case $command in
    scope)
        expect ''
        if [ -z "${MAKOTO_WINDOWS_DELEGATED_REVIEW+set}" ]; then die 'missing MAKOTO_WINDOWS_DELEGATED_REVIEW'; fi
        check_delegation "$MAKOTO_WINDOWS_DELEGATED_REVIEW" ;;
    materialize)
        # Write the operator policies and detached signatures in the layout
        # that the package verifier reads.
        expect DIRECTORY
        operator_inputs "$work/operator"
        encode '.[0]' "$work/operator" >"$work/policies"
        encode '.[1]' "$work/operator" >"$work/signatures"
        check "$work/written" release_gate operator "$argument_1" "$work/policies" "$work/signatures" ;;
    record)
        expect 'NAME SUBJECT'
        operator_inputs "$work/operator"
        approval_record "$work/record" "$argument_1" "$argument_2" "$work/operator"
        cat "$work/record" ;;
    *) refuse_usage "invalid command: $command" ;;
esac
finished=yes
