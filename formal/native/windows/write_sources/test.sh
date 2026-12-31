#!/bin/sh
# Regenerate both schedule plans and compare the old drivers' module order,
# generated Lean bytes and observations. Synthetic PE files never execute.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here/../$1" "$tmp/$1" >&2 || return 1
    printf '%s\n' "$tmp/$1"
}
case $# in
    0) bin=$(build write_sources) ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo "usage: $0 [CHECKER]" >&2; exit 2 ;;
esac
pair=${MAKOTO_PAIR_SOURCES:-$(build pair_sources)}
recipes=${MAKOTO_DIAGNOSTIC_CASES:-$(build diagnostic_cases)}
pe=${MAKOTO_PE_CASES:-$(build pe_cases)}
reader=${MAKOTO_PE_READER:-$(build pe_reader)}
projection=${MAKOTO_PROJECTION:-$(build projection)}
comparison=${MAKOTO_COMPARISON:-$(build comparison)}
mkdir "$tmp/checks"
cd "$tmp/checks"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}
echo '{}' >empty
"$pe" empty >pe.json
echo '{"part":36}' >request
"$recipes" request >recipes.json
mkdir checked
printf 'import PE\n' >checked/Checked.lean
printf 'not Lean' >checked/Checked.olean
printf 'parent report\r\n' >parent
parent_pin=$(shasum -a 256 parent | cut -c1-64)
lean_pin=$(shasum -a 256 checked/Checked.lean | cut -c1-64)
# The original drivers split an ascending sequence of bytes into the
# linked fwrite chunks. No bytes from the synthetic PE serve as stdout.
stream=000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f

diagnostics() {
    for name in octet pair; do
        jq -r --arg name "$name" '.images[$name]' prepare | xxd -r -p >binary
        "$reader" "$arch" binary >projection
        "$pe" projection >"$name".parsed
    done
    jq -n --arg arch "$arch" --slurpfile graphs graphs --rawfile octet octet.parsed --rawfile pair pair.parsed \
       '{mode:"requests",arch:$arch,graphs:$graphs[0],parsed:{octet:$octet,pair:$pair}}' >request
    "$bin" request >proposals
    jq 'del(.graphs.pair_first_alloc)' request >bad
    refuse bad
    : >sources
    for name in $(jq -r 'keys_unsorted[]' proposals); do
        jq --arg name "$name" '.[$name]' proposals >one
        template=$(jq -r '.kind//""' one)
        case "$template" in
            Octet) cp "$win/comparison/Octet.lean.in" code ;;
            Workspace|Parsed|Fatal) "$comparison" render one "$win/comparison/$template.lean.in" >code ;;
            '') "$pair" one >code ;;
            *) exit 1 ;;
        esac
        if [ -z "$template" ] && [ "$name" != PairAll ]; then
            jq -c --arg name "$name" '{($name):.}' code >>sources
        else
            jq -nc --arg name "$name" --rawfile code code '{($name):$code}' >>sources
        fi
    done
    jq -s '{mode:"waves",sources:add}' sources >request
    "$bin" request >response
    jq -c '.[][]' response >>jobs.jsonl
    for change in 'del(.sources.PairSecondReadStable)' '.sources.PairSecondAllocAll[0]="other"'; do
        jq "$change" request >bad
        refuse bad
    done
}

table() {
    jq --arg k "$1" --slurpfile g graphs \
       '.tables[$k]+{mode:"table",frames:$g[0][$k][0],links:$g[0][$k][1]}' prepared >request
    "$bin" request >response
    jq -c '.waves[][]' response >>jobs.jsonl
    jq -c --arg k "$1" '{($k):.entry}' response >>entries
    jq --arg kind "$kind" --slurpfile result response \
       '{mode:"audit",kind:$kind,case,arch,binary,frames,links,entry:$result[0].entry}' request >audit
    "$bin" audit >recovered
    jq -cj . recovered >actual
    jq -cj .waves response >expected
    cmp expected actual
    jq '.entry.responses+=1' audit >bad
    refuse bad
    jq '.links[0][0]=(.frames|length)' request >bad
    refuse bad
}

check() {
    jq -n --arg kind "$kind" '{mode:"plan",kind:$kind}' >query
    "$bin" query >plan
    jq -e '.batch==6 and .part==36' plan >/dev/null
    jq --arg arch "$arch" --arg kind "$kind" --arg stream "$stream" --slurpfile pe pe.json '
      {mode:"prepare",kind:$kind,arch:$arch,images:(.inputs|map(
          {key:.,value:(if .=="mask" or .=="octet" then $pe[0][$arch].imports_2 else $pe[0][$arch].imports_3 end)})
          |from_entries),
       entries:(if $kind=="writes" then .cases|map({key:.[0],value:{artifact:.[0],stdout_hex:$stream[0:(.[1]|add*2)]}})
                else .inputs|map({key:.,value:{artifact:.}}) end|from_entries)}' plan >prepare
    "$bin" prepare >prepared
    jq '.arch="unsupported"' prepare >bad
    refuse bad
    jq --slurpfile r recipes.json '.cases|map(.[0] as $k|{key:$k,value:(
        if $k=="mask" or ($r[0].special|index($k)) then $r[0].boundary else $r[0].normal end)})|from_entries' plan >graphs
    jq -c '.before[]|[.,null,[]]' plan >jobs.jsonl
    : >entries
    for case_name in $(jq -r '.cases[][0]' plan); do table "$case_name"; done
    if [ "$kind" = writes ]; then
        jq -c '.after[]|[.,null,[]]' plan >>jobs.jsonl
        jq -c '.outputs[],.mixed[]' prepared >>jobs.jsonl
        jq '.entries.mask.stdout_hex="00"' prepare >bad
        refuse bad
        core=writer
    else
        diagnostics
        core=reader
    fi
    "$projection" --plan "$core" >core.json
    # Core and release code is independently tested by core_links. Use
    # empty payloads here to check where these jobs enter each replay.
    jq --arg kind "$kind" '{mode:"proofs",kind:$kind,programs:"",core:.,releases:(.release|map_values(""))}' core.json >request
    "$bin" request >proofs
    jq -c '.[]' proofs >>jobs.jsonl
    jq -s --arg kind "$kind" --arg arch "$arch" --slurpfile core core.json \
       '{mode:"report",kind:$kind,arch:$arch,core:$core[0],directory:"checked",entries:add}' entries >request
    "$bin" request parent >report
    jq -e --arg parent "$parent_pin" --arg lean "$lean_pin" \
       '.report_sha256==$parent and .source_sha256=={"Checked.lean":$lean}' report >/dev/null
    jq '.entries|=del(.[keys[0]])' request >bad
    refuse bad parent
    jq -cSj --slurpfile plan plan --slurpfile p prepared --slurpfile jobs jobs.jsonl \
       '{jobs:[$jobs[][0]],sources:({($plan[0].generator):$p[0].main}+
         ([$jobs[]|select(.[1]!=null and .[1]!="")|{key:.[0],value:.[1]}]|from_entries)),
         entries:(.entries|map_values(del(.artifact))),controls:(.controls//{})}' report >"$arch-$kind.json"
}

for arch in x86_64 aarch64; do
    for kind in writes diagnostics; do check; done
done
shasum -a 256 -c "$here/reference.sha256"
echo 'Checked both Windows schedule drivers, ordered modules, sources, observations and refusal cases.'
