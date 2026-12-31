#!/bin/sh
# Independent C process observations and starting indices from the controlled run.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$work/security_trials"
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = 'invalid Arm security observation'
}

cases=$here/tests/program.json
jq -cs . "$here/tests/runs.jsonl" >runs
"$bin" starts "$cases" >requested
jq -c . requested >indices
cmp indices "$here/tests/starts.json"
"$bin" observe "$cases" runs >summary
jq -e '.cases == 4096 and
    .results == {secure:1286,disabled:192,nonsecure:1338,root:512,realm:576,invalidTag:192} and
    .transcript_sha256 == "ba0f517be408f9c674b2156340451ceec48566117fed14f1819be6a37b988d19"' summary >/dev/null
for edit in '.[0][0] = 0' '.[0][1] += "\n"' '.[0][2] = ""' '.[-1][0] = 1' \
    '.[-1][2] = "extra"' 'del(.[1])' '. + [.[0]]' '.[8][1] = .[6][1]'; do
    jq "$edit" runs >bad
    refuse observe "$cases" bad
done
for edit in '.sail.el2 = "root"' '.sail.el3 = ["generic","mode64"]' \
    '.sail.current = "root"' '.sail.current[0] = "state"' 'del(.locations.Unreachable)'; do
    jq "$edit" "$cases" >bad
    refuse starts bad
done

edits=$here/changes.json
# Supply the original edit sites without any other upstream code.
jq 'reduce .controls[] as $x ({}; .[$x[0]][$x[1]] += ("\n" + $x[3]))' "$edits" >parts
"$bin" edits parts "$edits" >changed
jq -e 'length == 51 and .[0][0:3] == ["sail","ELUsingAArch32","program"] and
    (.[0][3] | contains("false")) and .[-1][2] == "declarations"' changed >/dev/null
jq 'del(.sail.ELUsingAArch32)' parts >bad
refuse edits bad "$edits"
jq '.generated = .sail' "$cases" >pair
jq '[range(51) | null]' "$edits" >rejected
"$bin" classify pair "$edits" rejected >tags
jq -e 'length == 51 and all(.[]; .[3] == "rejected")' tags >/dev/null
jq -s '.[0] as $record | .[1] | .[0] = ($record.sail|del(.layout))' pair rejected >nochange
refuse classify pair "$edits" nochange
"$bin" malformed pair "$edits" >variants
jq -e 'length == 10 and .[0][2].generated.el3 == "unsafe text!" and
    .[-1][2].sail.layout.rme == 258' variants >/dev/null
"$bin" packet pair >forged
jq -e '(.[0]|length)==10 and .[1].sail.el3=="mode64" and .[1].generated.el3=="mode64"' forged >/dev/null
refuse unit pair "$here/components.json" changed "$here/control.c.in"
refuse malformed pair "$here/components.json"
echo 'Matched 4,096 Arm decisions across 385 processes and checked source, tree and packet edits.'
