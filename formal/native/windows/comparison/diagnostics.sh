#!/bin/sh
# Regenerate the diagnostic archive without compiling, loading or executing
# its synthetic PE files. diagnostic_cases is independent of the generators.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
# shellcheck source=/dev/null
. "$here/checks.sh"
bin=$1 cases=$2 writer=$3 pair=$4 images=$5 loader=$6
echo '{}' >empty
"$images" empty >all-images
echo '{"part":36}' >query
"$cases" query >plan
jq '.normal as $row | .modules|map_values($row)' plan >normal
jq '. as $p | .modules|with_entries(.value=(if (.key as $k|$p.special|index($k)) then
    $p.boundary else $p.normal end))' plan >full
test "$("$bin" graphs normal)" = ok
for key in $(jq -r '.modules|keys[]' plan); do
    jq --arg k "$key" 'del(.[$k])' normal >bad
    refuse "$bin" graphs bad
    jq --arg k "$key" --slurpfile p plan '.[$k]=$p[0].incomplete' normal >bad
    refuse "$bin" graphs bad
done
jq '{task:"terminal",arch:"x86_64",frames:(.ambiguous[0]|length),links:.ambiguous[1]}' plan >bad
refuse "$pair" bad
grep -Fq 'final responses' error

# The independent fixture stores the six cases by key. Preserve declaration
# order when requesting the Lean main program, including the two read errors.
jq --slurpfile p plan '[($p[0].modules|keys_unsorted[]) as $name |
  .diagnostics[] | select(.[0]==$name) |
  .[3]=((if .[0]|endswith("alloc") then "scratch_bytes allocation failed\n"
          else "read_byte: stdin read failed\n" end)|explode)]' cases.json >events
jq --rawfile prelude prelude '{task:"coverage",prelude:$prelude,controls:.controls}' cases.json >coverage
"$pair" coverage >PairAll.lean

parsed() {
    jq -n --arg m "$1" --rawfile text "$2" \
        '{kind:"Parsed",module:$m,parsed:$text}' >request
    "$bin" render request "$here/Parsed.lean.in" >"$1"Parsed.lean
}

make_images() {
    jq --arg arch "$arch" --arg image "$1" --rawfile prelude prelude --slurpfile events events \
      '.[$arch]|{mode:"errors",arch:$arch,prelude:$prelude,cases:$events[0],
        images:[["octet",.imports_2],["workspace",.imports_3],["pair",.[$image]]]}' all-images >request
    "$writer" request >generated
    jq -j . generated >DiagnosticMain.lean
    for name in pair octet; do
        jq -r --arg n "$name" '.images[]|select(.[0]==$n)|.[1]' request | xxd -r -p >image
        "$loader" "$arch" image >proposal
        "$images" proposal >"$name".parsed
    done
    parsed OctetRead octet.parsed
    for module in PairFirstRead PairSecondRead PairFirstAlloc PairSecondAlloc; do
        parsed "$module" pair.parsed
    done
}

family() {
    jq -n --arg arch "$arch" --arg k "$1" --arg m "$2" --rawfile prelude prelude \
        --slurpfile graph "$graph" '$graph[0][$k] as $g |
        {case:$k,module:$m,arch:$arch,prelude:($prelude+"namespace "+$m+"\n"),
         frames:($g[0]|length),size:($g[1]|length),links:$g[1],part:36,batch:6}' >family
    for task in arrivals stable conclude; do
        jq --arg task "$task" '.task=$task' family >request
        "$pair" request >"$task.json"
    done
    jq -n --arg name "$2" --slurpfile a arrivals.json --slurpfile s stable.json \
        --slurpfile c conclude.json --rawfile pe "$2"Parsed.lean '
        $a[0][0]+$s[0][1]+{
          ($name+"Arrivals"):$a[0][1], ($name+"Terminals"):$s[0][0],
          ($name+"Stable"):$s[0][2], ($name+"All"):$c[0][1], ($name+"Parsed"):$pe}' >"$2.json"
}

render() {
    graph=$1
    test "$("$bin" graphs "$graph")" = ok
    jq '{kind:"Workspace",size:(.workspace_alloc[0]|length)}' "$graph" >request
    "$bin" render request "$here/Workspace.lean.in" >WorkspaceAll.lean
    for key in octet_read pair_first_read; do
        module=$(jq -r --arg k "$key" '.modules[$k]' plan)
        jq --arg k "$key" --arg m "$module" \
            '{kind:"Fatal",module:$m,case:$k,size:(.[$k][0]|length)}' "$graph" >request
        "$bin" render request "$here/Fatal.lean.in" >"$module"Fatal.lean
    done
    family pair_second_read PairSecondRead
    family pair_first_alloc PairFirstAlloc
    family pair_second_alloc PairSecondAlloc
    jq -cSj -s --rawfile main DiagnosticMain.lean --rawfile w WorkspaceAll.lean \
        --rawfile octet "$here/Octet.lean.in" --rawfile all PairAll.lean \
        --rawfile op OctetReadParsed.lean --rawfile of OctetReadFatal.lean \
        --rawfile pp PairFirstReadParsed.lean --rawfile pf PairFirstReadFatal.lean \
        'add+{DiagnosticMain:$main,WorkspaceAll:$w,OctetAll:$octet,PairAll:$all,
             OctetReadParsed:$op,OctetReadFatal:$of,PairFirstReadParsed:$pp,PairFirstReadFatal:$pf}' \
        PairSecondRead.json PairFirstAlloc.json PairSecondAlloc.json >"$2"
}
difference() {
    jq -n --arg change "$1" --slurpfile before "$arch-normal" --slurpfile after changed \
        '{change:$change,before:$before[0],after:$after[0]}' >request
    test "$("$cases" request)" = true
}
for arch in aarch64 x86_64; do
    make_images imports_5
    render full "$arch-full"
    jq --arg arch "$arch" '{arch:$arch,part:36,sources:.}' "$arch-full" >request
    test "$("$cases" request)" = true
    jq '.sources.PairAll=""' request >bad
    refuse "$cases" bad
    render normal "$arch-normal"
    make_images imports_2
    render normal changed
    difference image
done
make_images imports_5
for edit in $(jq -r '.tables|keys[]' plan); do
    jq --arg k "$edit" --slurpfile p plan '.[$k]=$p[0][$p[0].tables[$k]]' normal >alternative
    render alternative changed
    difference "$edit"
done
jq '{substitute:.}' x86_64-normal >request
"$cases" request >substitutions
test "$(jq length substitutions)" = 4
for module in $(jq -r 'keys[]' substitutions); do
    jq -j --arg m "$module" '.[$m]' x86_64-normal >original
    jq -j --arg m "$module" '.[$m]' substitutions >replacement
    refuse "$bin" source original replacement
done
echo 'Checked the 65 diagnostic modules on each target and the effect of image and table edits.'
