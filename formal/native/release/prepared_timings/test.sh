#!/bin/sh
# One complete synthetic run. Ratios on each clock are 0.5, 1 and 2.
# These are byte fixtures, no dynamic library is loaded.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prepared-timings.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
cd "$tmp"
check=./target/debug/prepared_timings
sha() { shasum -a 256 < "$1" | cut -d ' ' -f 1; }
echo binary > binary
cp binary adapter
printf '{}' > library
echo '{}' > program
cp program consumer
echo public > three-call.dylib
echo benchmark > driver
core=sha256:$(printf 'makoto.core.v1\000{}' | shasum -a 256 | cut -d ' ' -f 1)
jq -n --arg hash "$(sha binary)" --arg core "$core" '
    {image_sha256:$hash,partitions:{a:1,b:2,c:3,d:4,e:5,f:6,g:7,h:8,i:9,j:10}} as $p |
    {image_sha256:$hash,compiler_sha256:"compiler",source_ofuda:"source",
     machine:{preflight:$p,crc64:$p,crc64_progress:$p,complete_frame:$p,completion:$p},
     encoder:{library_core:$core,benchmark_core:$core}}' > proof
jq '{benchmark_program:.encoder,rust_reference:"reference"}' proof > reference
jq --arg hash "$(sha three-call.dylib)" '
    {source_certificate:.source_ofuda,image_sha256:$hash,canonical_core:.encoder.library_core}' proof > public
mkdir one-call three-call
csv=one-call/process-0.csv
echo 'process,pair,rust_first,bytes,corpus,frame_length,output_capacity,operations,rust_cpu_ns,makoto_cpu_ns,rust_wall_ns,makoto_wall_ns,guard_sum' > "$csv"
for n in 0 8 32 118 119 120 127 128 256 1024 4096 16384 65535; do
    prefix=1
    if [ "$n" -ge 128 ]; then prefix=2; fi
    if [ "$n" -ge 16384 ]; then prefix=3; fi
    frame=$((40+n+prefix))
    work=$((33554432/frame))
    if [ "$work" -gt 250000 ]; then work=250000; fi
    if [ "$work" -lt 512 ]; then work=512; fi
    for corpus in ASCII multilingual; do
        row="$n,$corpus,$frame,$frame,$work"
        printf '0,0,true,%s,1,2,4,2,0\n0,1,false,%s,2,2,2,2,0\n0,2,true,%s,4,2,1,2,0\n' "$row" "$row" "$row" >> "$csv"
    done
done
cp "$csv" three-call/
jq -n --slurpfile p proof --arg csv "$(sha "$csv")" --arg public "$(sha public)" \
    --arg image "$(sha three-call.dylib)" --arg driver "$(sha driver)" --arg ref "$(sha reference)" '
    {cases:26,median_wins:0,median_ties:26,median_losses:0,minimum:1,maximum:1,
     pair_wins:26,pair_ties:26,pair_losses:26} as $summary |
    {rust_ns:2,makoto_ns:2,paired_speedup:1,pair_wins:1,pair_ties:1,pair_losses:1,pairs:3,
     process_median_speedups:[1]} as $stats |
    {processes:1,pairs_per_process:3,files:{"process-0.csv":$csv},
     cases:([([0,8,32,118,119,120,127,128,256,1024,4096,16384,65535][] | tostring) as $n |
          ("ASCII","multilingual") as $c | {key:($n+":"+$c),value:{cpu:$stats,wall:$stats}}] | from_entries),
     clocks:{cpu:$summary,wall:$summary}} as $route |
    {adapter_image_sha256:$p[0].image_sha256,compiler_sha256:"compiler",public_signed_source:"source",
     benchmark_core:$p[0].encoder.benchmark_core,public_build_sha256:$public,public_image_sha256:$image,
     benchmark_sha256:$driver,reference_receipt_sha256:$ref,rust_reference:"reference",
     one_call:$route,three_call:$route}' > base
cp base timing
"$check" 1 1 > report
jq -e '.measurements.one_call.cpu.median_ties == 26 and .measurements.three_call.wall.pair_losses == 26' report >/dev/null
reject() {
    code=0
    "$check" 1 1 > report 2>/dev/null || code=$?
    test "$code" = 1 && test ! -s report
}
for mutation in '.rust_reference = "other"' '.benchmark_core = "other"' '.public_image_sha256 = "other"' \
    '.one_call.cases["118:ASCII"].cpu.process_median_speedups[0] = 2' \
    '.three_call.clocks.wall.minimum = 2' '.one_call.clocks.cpu.median_ties = 25'; do
    jq "$mutation" base > timing
    reject
done
# Refresh the file identity to exercise the raw sample checks.
for mutation in '2d' '2s/true/false/' '2s/,41,/,42,/' '2s/,4,2,0$/,NaN,2,0/'; do
    sed "$mutation" three-call/process-0.csv > "$csv"
    jq --arg sha "$(sha "$csv")" '.one_call.files["process-0.csv"] = $sha' base > timing
    reject
done
echo 'Prepared library measurement controls passed'
