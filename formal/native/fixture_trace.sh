#!/bin/bash
# Observe the closed fixtures of a linked library in the independent ARM
# interpreter. The callers check the call sites and own the evidence.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
usage() {
    cat <<'EOF'
usage: fixture_trace.sh closed|literal IMAGE CORE CODE
       fixture_trace.sh units|changed IMAGE CORE REQUEST
       fixture_trace.sh text IMAGE CORE
       fixture_trace.sh changes IMAGE CORE WORD IMAGE IMAGE IMAGE IMAGE
EOF
}
bad() { usage >&2; exit 2; }
mode=${1-}
case $mode in
    -h|--help) usage; exit 0 ;;
    closed|literal|units|changed) [ "$#" = 4 ] || bad ;;
    text) [ "$#" = 3 ] || bad ;;
    changes) [ "$#" = 8 ] || bad ;;
    *) bad ;;
esac
native=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/fixture-trace.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/closed_fixtures/tools.sh
. "$native/closed_fixtures/tools.sh"
closed_start "$2" "$3"
given=$work/given

# project MODE OBSERVATION CODE OUTPUT
project() { checked "$4" "$loans" "$1" "$2" "$3"; }

# text_sites FOLDER OUTPUT: both closed Text routines. The checker of the
# Text loans projects each handoff before the execution continues. A
# checker refuses with status 1, the symbolic model with status 3. A step
# that fails for another reason has status 2.
text_sites() {
    local folder=$1 id pending answers=$work/answers
    closed_run "$folder" abi package - >"$work/abi" || return $?
    id=$(closed_id payload byte_and_string_payloads) || return 2
    echo "[$id]" >"$work/one" || return 2
    closed_run "$folder" code package - "$work/one" >"$work/short" || return $?
    text_checkers || return 2
    project --setup "$work/abi" "$work/short" "$work/setup" || return $?
    id=$(closed_id text owns_validated_bytes_and_preserves_failures) || return 2
    text_stack "$folder" "$id" release "$work/plan" closed || return $?
    echo "[$id]" >"$work/one" || return 2
    closed_run "$folder" code package - "$work/one" >"$work/long" || return $?
    echo '[]' >"$answers" || return 2
    while :; do
        closed_run "$folder" text package - "$work/plan" "$answers" >"$work/observed" || return $?
        pending=$(jq 'has("pending")' "$work/observed") || return 2
        if [ "$pending" = false ]; then break; fi
        jq -c .pending "$work/observed" >"$work/loan" || return 2
        project --loan "$work/loan" "$work/long" "$work/verdict" || return $?
        jq -c --slurpfile loan "$work/loan" --slurpfile verdict "$work/verdict" \
            '.+[[$loan[0],$verdict[0]]]' "$answers" >"$work/more" || return 2
        mv "$work/more" "$answers" || return 2
    done
    closed_run "$folder" short package - "$work/setup" >"$work/compared" || return $?
    jq -acjS --slurpfile setup "$work/setup" --slurpfile short "$work/compared" '
        $setup[0] as $s | $short[0] as $c |
        {declarations:(.declarations+$c.declarations),forbidden:$s.word,
         sites:(.sites+[$s.site+{unsigned_length_and_room:$c.pairs}])}' "$work/observed" >"$2" || return 2
}

case $mode in
    units|changed)
        action=steps
        if [ "$mode" = changed ]; then action=changed; fi
        closed_cache
        closed_run "$given" "$action" "$cache" - "$4" ;;
    literal)
        closed_cache
        closed_run "$given" literals "$cache" - >"$work/observed"
        jq -c 'map(.fid)' "$work/observed" >"$work/ids"
        closed_run "$given" code "$cache" - "$work/ids" >"$4"
        cat "$work/observed" ;;
    closed)
        jq -c '.core+.package|sort' "$cases" >"$work/names"
        closed_cache
        closed_run "$given" domains "$cache" - "$work/names" >"$work/observed"
        refused=
        loan_controls literals
        jq -c '.fixtures|map(.[3])' "$work/observed" >"$work/ids"
        closed_run "$given" code "$cache" - "$work/ids" >"$4"
        printf '{"controls":%s,' "$refused"
        tail -c +2 "$work/observed" ;;
    text)
        text_sites "$given" "$work/sites"
        cat "$work/sites" ;;
    changes)
        # A changed instruction leaves the frozen tables of the image valid.
        word=$4
        shift 4
        mkdir "$work/altered"
        cp "$given/index" "$given/ranges" "$work/altered/"
        : >"$work/diagnostics"
        for changed in "$1" "$2" "$3"; do
            cp -- "$changed" "$work/altered/image"
            status=0
            text_sites "$work/altered" "$work/sites" 2>"$work/diagnostic" || status=$?
            if [ "$status" = 0 ]; then
                echo 'fixture mutation survived' >&2
                exit 1
            fi
            malformed=0
            grep -q '^invalid closed fixture observation$' "$work/diagnostic" || malformed=$?
            case $status:$malformed in
                1:1|3:1) ;;
                *) cat "$work/diagnostic" >&2; exit 1 ;;
            esac
            [ -s "$work/diagnostic" ] || exit 1
            jq -Rsc 'rtrimstr("\n")' "$work/diagnostic" >>"$work/diagnostics"
        done
        cp -- "$4" "$work/altered/image"
        visited=$(closed_run "$work/altered" visits package - "$word")
        jq -cjs --argjson visited "$visited" '{diagnostics:.,$visited}' "$work/diagnostics" ;;
esac
finished=yes
