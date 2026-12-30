#!/usr/bin/env bash
# Share the linked image, fixture layouts and final proof-file hashes
# across the closed call-site and execution-bound checks.
set -euo pipefail
usage() {
    echo 'usage: check.sh closed IMAGE CORE OUT'
    echo '       check.sh text --domains-only IMAGE CORE OUT'
    echo '       check.sh text IMAGE CORE OUT EMPTY BULK UTF8 CONTROL GUARDS [--vector DIR] [--scalar DIR]'
    echo '       check.sh literal IMAGE CORE OUT DOMAINS GUARDS PARSE FORMAT CRC CONTROL UTF8 [--vector DIR] [--scalar DIR]'
}
bad() { usage >&2; exit 2; }
mode=${1-}
case $mode in
    --help|-h) usage; exit 0 ;;
    closed|text|literal) shift ;;
    *) bad ;;
esac
if [[ $mode = text && ${1-} = --domains-only ]]; then mode=domains; shift; fi
[[ $# -ge 3 ]] || bad
image=$1 core=$2 out=$3
shift 3
folder() { (cd -- "$1" && pwd -P); }
case $mode in
    domains|closed) [[ $# = 0 ]] || bad ;;
    text)
        [[ $# -ge 5 ]] || bad
        empty=$(folder "$1"); bulk=$(folder "$2"); utf=$(folder "$3")
        control=$(folder "$4"); guards=$(folder "$5")
        shift 5 ;;
    literal)
        [[ $# -ge 7 ]] || bad
        domains=$(folder "$1"); guards=$(folder "$2")
        parse=$(folder "$3"); format=$(folder "$4"); crc=$(folder "$5")
        control=$(folder "$6"); utf=$(folder "$7")
        shift 7 ;;
esac
if [[ $mode = literal || $mode = text ]]; then
    vector=$utf/vector scalar=$utf/scalar
    while [[ $# -gt 0 ]]; do
        [[ $# -ge 2 ]] || bad
        case $1 in
            --vector) vector=$(folder "$2") ;;
            --scalar) scalar=$(folder "$2") ;;
            *) bad ;;
        esac
        shift 2
    done
fi
native=$(folder "$(dirname "$0")/../..")
work=$(mktemp -d "${TMPDIR:-/tmp}/fixture-calls.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(folder "$work")
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
checker=${MAKOTO_FIXTURE_PROGRESS:-$(literal_build release/fixture_progress)}
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
cp "$image" "$work/image"
cp "$core" "$work/core"
dest=$work/proofs
mkdir "$dest"
compile() { sh "$release/guard_observer/compile.sh" "$dest/$1.lean" "$dest" "$2" >&2; }
trace() {
    local job=$1
    shift
    MAKOTO_CLOSED_FIXTURES=${MAKOTO_CLOSED_FIXTURES:-$(literal_build closed_fixtures)}
    export MAKOTO_CLOSED_FIXTURES
    MAKOTO_IMAGE_READER=$reader MAKOTO_TEXT_LOANS=${loans:-} \
        bash "$native/fixture_trace.sh" "$job" "$work/image" "$work/core" "$@"
}
cd "$work"
if [[ $mode != closed ]]; then
    "$reader" index image >index
    "$reader" linkage image >linkage
fi
if [[ $mode = domains || $mode = text ]]; then
    "$reader" ranges image core >ranges
    "$checker" --views core ranges image index linkage >views
fi
case $mode in
    closed)
        calls=${MAKOTO_CLOSED_CALLS:-$(literal_build release/closed_calls)}
        trace closed body >observed
        "$calls" observed body >result
        jq -ejr '.[1]' result >"$dest/FixtureDomains.lean"
        sh "$release/guard_observer/compile.sh" "$dest/FixtureDomains.lean" "$dest" >&2
        "$checker" --record result >report
        "$checker" --closed report "$dest/FixtureDomains.lean" image >"$dest/domains.json"
        jq -er '"Accepted callee domains at \(.sites|length) reachable fixture call sites"' report >summary ;;
    domains)
        loans=${MAKOTO_TEXT_LOANS:-$(literal_build release/text_loans)}
        flow=${MAKOTO_LINKED_FLOW:-$(literal_build linked_flow)}
        trace text >observed
        "$checker" --short core ranges image >short
        jq -ce .flow views >request
        "$flow" one request short >depths
        jq -cen --slurpfile v views --slurpfile d depths --slurpfile t observed '
            $v[0] as $x | $t[0] as $s |
            ($x.edges | del(.start)) + {
                short:[$x.base,$x.words,$d[0][0]],
                text:[$x.progress.start,$x.call,$x.copy,$x.progress.write,$x.progress.utf],
                declarations:$s.declarations, sites:$s.sites
            }' >packet
        "$loans" packet "$release/text_loans/"{control,validator,write,memory}.lean.inc >result
        head -n 1 result >header
        tail -n +2 result >"$dest/TextFixtureDomains.lean"
        search=$dest:$formal/.lake/build/lib/lean
        for name in Flow TextCopy TextObject; do
            sh "$release/guard_observer/compile.sh" "$native/$name.lean" "$dest" "$search" plain >&2
        done
        sh "$release/guard_observer/compile.sh" "$dest/TextFixtureDomains.lean" "$dest" "$search" plain >&2
        jq -ces '.[0].address + {report:.[1]}' views header >checks
        "$loans" --edits checks image >edits
        for i in 0 1 2 3; do
            jq -ce ".[$i]" edits >row
            "$checker" --change row image >"case-$i"
        done
        forbidden=$(jq -er .forbidden observed)
        trace changes "$forbidden" case-{0,1,2,3} >observations
        jq -ces '.[0]+.[1]' checks observations >final
        "$loans" --final final image "$dest/TextFixtureDomains.lean" >report
        "$checker" --report report >"$dest/domains.json"
        jq -er '"Accepted \(.sites|length) Text fixture call-site verdicts"' report >summary ;;
    text)
        progress=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
        "$checker" --body core ranges image >body
        jq -ce .edges views >edges
        "$progress" edges edges body >graph
        jq -ces '.[0].progress+{graph:.[1]}' views graph >packet
        "$checker" --text packet body image "$empty" "$bulk" "$utf" "$guards" \
            "$release/text_fixture_progress.lean.inc" "$release/fixture_progress/Text.lean.inc" >result
        jq -ejr '.[1]' result >"$dest/TextFixtureProgress.lean"
        compile TextFixtureProgress "$dest:$empty:$bulk:$utf:$vector:$scalar:$control:$guards/normal:$guards/reload:$guards/text:$guards/text/object:$guards/text/domains:$guards/final:$formal/.lake/build/lib/lean"
        "$checker" --record result >report
        "$checker" --object report "$dest/TextFixtureProgress.olean" >"$dest/text-fixture-progress.json"
        "$checker" --bound report >summary ;;
    literal)
        trace literal body >observed
        "$checker" --layout index linkage >layout
        jq -ces '.[0]+{entries:.[1]}' layout observed >packet
        "$checker" packet body image "$domains" "$guards" "$parse" "$format" "$crc" \
            "$release/literal_fixture_progress.lean.inc" "$release/fixture_progress/Module.lean.inc" >result
        jq -er '.[1][][0]' result >names
        search=$dest:$domains:$guards/normal:$guards/reload:$guards/units:$parse:$parse/arguments:$format
        for i in 0 1 2 3; do search=$search:$format/cache$i; done
        search=$search:$crc:$control:$utf:$vector:$scalar
        i=0
        while IFS= read -r name; do
            [[ $name =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || bad
            jq -ejr ".[1][$i][1]" result >"$dest/$name.lean"
            compile "$name" "$search"
            i=$((i+1))
        done <names
        "$checker" --record result >report
        "$checker" --report report >"$dest/literal-fixture-progress.json"
        jq -er --arg q "'" '"[" + (.entries | keys_unsorted | map($q + . + $q) | join(", ")) + "]"' report >summary ;;
esac
cd - >/dev/null
cmp "$image" "$work/image"
cmp "$core" "$work/core"
mkdir -p "$out"
cp -R "$dest/." "$out/"
cat "$work/summary"
