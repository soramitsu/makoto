#!/bin/sh
# Check the pinned contributor scope of the Windows reviews. The other two
# commands serve the release scripts on a native Windows host.
#
# `scope` runs on the producer before a compiler exists. It needs only jq,
# a SHA-256 tool and basic utilities. Qualification compares the same pin
# again with the Makoto policy reader, which shares no code with it.
# shellcheck disable=SC2016,SC2094,SC2154
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
. "$win/host/receipt.sh"
. "$win/host/approval.sh"
usage="usage: $program [scope]
       $program materialize DIRECTORY
       $program record NAME SUBJECT"

# require_utf8 FILE refuses text that jq would repair by replacing bytes.
# jq also damages valid characters in some lines above 4 KiB, so that such
# a file is refused too. A native jq reads only standard input without
# translating line ends.
require_utf8() {
    present "$1"
    jq -jRs . <"$1" | cmp -s - "$1" || die "invalid UTF-8 in $1"
}
# require_review FILE accepts the JSON of one signature file. An ordinary
# parse keeps the last of two equal names, but the event stream shows both:
# each value and each container then has a path of its own. The file holds
# names and hexadecimal text. Numbers, control characters and replacement
# characters are refused, since jq does not keep their original spelling.
require_review() {
    require_utf8 "$1"
    require_json "$1"
    finding=$(jq -rn --stream '[inputs|if length==2 then .[0] else .[0][:-1] end]|group_by(.)|
        map(select(length>1)|.[0])|if .==[] then "ok" else "duplicate JSON key \(min_by(length)|last)" end' <"$1") ||
        die "invalid JSON in $1"
    [ "$finding" = ok ] || die "$finding"
    jq -e 'def plain: all(explode[];.>=32 and .!=65533);
        all(..;if type=="object" then all(keys_unsorted[];plain) elif type=="string" then plain else type!="number" end)' \
        <"$1" >/dev/null || die "unexpected number or character in $1"
}
# check_scope PIN rebuilds the scope from the checked-in files.
check_scope() {
    for name in signatures provider-signatures; do
        require_review "$reviews/$name.json"
        encode . <"$reviews/$name.json" >"$work/$name" || exit 1
    done
    for name in console crypto echo files gate tls; do
        require_utf8 "$reviews/policies/$name.toml"
        encode -Rs --arg name "$name" '{($name):.}' <"$reviews/policies/$name.toml" || exit 1
    done >"$work/policies"
    encode -n --slurpfile first "$work/signatures" --slurpfile second "$work/provider-signatures" \
        --slurpfile policies "$work/policies" \
        '{schema:"makoto.windows.delegated-review.v1",reviews:($first+$second),policies:($policies|add)}' \
        >"$work/scope" || exit 1
    scope=$(sha256 "$work/scope") || exit 1
    [ "$1" = "sha256:$scope" ] || die 'Windows contributor review differs from the externally approved scope'
}

command=${1:-scope}
if [ "$#" -gt 0 ]; then shift; fi
options '' '' "$@"
case $command in
    scope)
        expect ''
        if [ -z "${MAKOTO_WINDOWS_DELEGATED_REVIEW+set}" ]; then die 'missing MAKOTO_WINDOWS_DELEGATED_REVIEW'; fi
        check_scope "$MAKOTO_WINDOWS_DELEGATED_REVIEW" ;;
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
