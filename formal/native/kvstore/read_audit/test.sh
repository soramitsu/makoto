#!/bin/sh
# Golden hashes captured from the independent proof and control drivers.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/read_audit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
checker=./target/debug/read_audit
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
refuse() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected output for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked read observation' err
}

"$checker" runs > runs
matches runs 0cabf21fe31a2e426423a17186b0d6114a9116168262553fe0fe942daeec03b5

# The nine distinct paths cover success and failures 1 through 28.
jq -c '. as $d | [.observations[] | .events as $events | .runs[] as $i |
   ($d | del(.observations)) + {i:$i,events:$events,status:(if $i==0 then 0 else 1 end),
   observed:(if $i==0 then null else $i end)}] | sort_by(.i)[] |
   del(.i) + {failure:.observed}' "$here/observations.json" > cases
test "$(wc -l < cases)" -eq 29
while IFS= read -r row; do
    printf '%s\n' "$row" > request
    "$checker" reads request >> replies
done < cases
matches replies 00f073891847ba5e2068092e3e2a95759a5caf5aa31ee225a3ab5279b740091d
head -1 cases > success
for edit in '.main+=4' '.show+=4' '.status=1' '.observed=1' '.ret=null'; do
    jq "$edit" success > bad
    refuse reads bad
done
for pair in 0 1 2; do
    for part in 0 1; do
        jq ".sites[$pair][$part][0]=\"other\"" success > bad
        refuse reads bad
    done
done
for index in 1 17 22 28; do
    sed -n "$index p" cases > selected
    for field in 0 1 2 3 4 5 6 7; do
        jq ".events[-1][$field]=null" selected > bad
        refuse reads bad
    done
done

# Small synthetic text section. The last BL calls a drop routine before
# the entry point. The generated module exercises both possible replies.
printf '%s\n' '{"entry":4294967552,"show":4294968832,"drop":4294967536,"addr":4294967296,"offset":0,"size":2048}' > layout
dd if=/dev/zero of=image bs=2048 count=1 2>/dev/null
xxd -r -c 32 - image <<'WORDS'
000001b0: 20008052
000001e0: 220080520701009440fd0736
000003a4: 0200805296000094a0100036
00000548: 220080522d00009413000052e0830191e6feff97e00313aa15ffff17
000005c0: e0830191cbfeff97fafeff17
WORDS
template="$here/../ReadSites.lean.inc"
"$checker" sites layout image "$template" > generated
matches generated d229117f494b7b44b8127307cd9b8967087d334cf2603b4521e3e8f5207d1314
tail -n +9 generated > ReadSites.lean
matches ReadSites.lean 04e2a8c87879a421e00a213bf2e26c0483c5fc5993e1ecb1e76b2a67b47a35cc
for edit in '.size=1483' '.addr=.entry+1' '.offset=1'; do
    jq "$edit" layout > bad
    refuse sites bad image "$template"
done
cat "$template" "$template" > duplicate
refuse sites layout image duplicate
if [ "$#" = 1 ]; then
    export LEAN_PATH="$tmp"
    export PATH="$1:$PATH"
    mkdir -p audit/NativeProof
    cp "$here/../../../lean/audit/NativeProof/AxiomCheck.lean" audit/NativeProof/
    for module in audit/NativeProof/AxiomCheck ReadSites; do
        "$1/lean" -DautoImplicit=false -DwarningAsError=true -o "$module.olean" "$module.lean"
    done
    "$1/leanchecker" ReadSites
fi
echo 'Matched 29 runs and 26 read calls. Rejected 43 changed observations and four invalid inputs.'
