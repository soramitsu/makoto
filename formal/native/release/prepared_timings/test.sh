#!/bin/sh
# One complete synthetic run. Ratios on each clock are 0.5, 1 and 2.
# These are byte fixtures, no dynamic library is loaded.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prepared-timings.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/build.sh" "$tmp" "$@"
cd "$tmp"
check=./check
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
jq -e '.rust == "reference" and (has("makoto_reference") | not) and
    .measurements.one_call.cpu.median_ties == 26 and .measurements.three_call.wall.pair_losses == 26' report >/dev/null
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

# These are the archived sums for the fixed 16-string sequence. Preserve
# both clocks and the deliberately synthetic ties and losses above.
cp three-call/process-0.csv archived.csv
awk -F, '
    BEGIN {
        OFS=","
        split("22250000 14171875 30687500 25297376 29884516 22873228 16577424 32666327 16312672 4241362 1033718 260096 54784", a, " ")
        split("22250000 30812500 16062500 25191780 24431897 35377896 33154848 32666321 12596936 4241362 1033718 260614 59392", m, " ")
    }
    NR==1 { gsub("rust_", "reference_"); print; next }
    { i=1+int((NR-2)/6); $13=$5=="ASCII" ? a[i] : m[i]; print }
' archived.csv > modern.csv
cp modern.csv "$csv"
cp modern.csv three-call/process-0.csv
original=three-call/original-report.json
cp driver driver.input
cp consumer crc_reference.mkt
jq -n --arg csv "$(sha modern.csv)" --arg image "$(sha three-call.dylib)" --arg build "$(sha public)" \
    --arg seed "$(sha binary)" --arg input "$(sha driver)" --arg crc "$(sha consumer)" '
    {makoto_reference:{kind:"makoto",seed_sha256:$seed,driver_input_sha256:$input,crc_source_sha256:$crc},
     image_sha256:$image,native_build_receipt_sha256:$build,sanitized:false,
     samples:[{sha256:$csv}],processes:1,pairs_per_process:3}' > original
cp original "$original"
jq --slurpfile other original --arg digest "$(sha original)" '
    del(.rust_reference) | .makoto_reference=$other[0].makoto_reference | .sanitized=false |
    .three_call_receipt_sha256=$digest |
    (.one_call,.three_call) |= (
        .files["process-0.csv"]=$other[0].samples[0].sha256 |
        (.cases[] | .cpu,.wall) |= (.reference_ns=.rust_ns | del(.rust_ns))
    )' base > modern
cp modern timing
"$check" 1 1 > report
jq -e --slurpfile other original '
    .makoto_reference == $other[0].makoto_reference and .sanitized==false and (has("rust") | not) and
    .measurements.one_call.cpu.median_ties == 26 and .measurements.three_call.wall.pair_losses == 26' report >/dev/null
for mutation in '.rust_reference = "reference"' 'del(.makoto_reference)' \
    '.three_call_receipt_sha256 = .public_build_sha256' '.reference_receipt_sha256 = .public_build_sha256' \
    '.one_call.cases["0:ASCII"].cpu.reference_ns = 1' \
    '.three_call.cases["0:ASCII"].wall |= (.rust_ns=.reference_ns | del(.reference_ns))'; do
    jq "$mutation" modern > timing
    reject
done
for mutation in '.makoto_reference.kind="other"' '.makoto_reference.seed_sha256=("z"*64)' \
    '.makoto_reference.driver_input_sha256="ab"' 'del(.makoto_reference.crc_source_sha256)'; do
    jq "$mutation" original > "$original"
    jq --slurpfile other "$original" --arg digest "$(sha "$original")" \
        '.makoto_reference=$other[0].makoto_reference | .three_call_receipt_sha256=$digest' modern > timing
    reject
done
for mutation in '.makoto_reference.seed_sha256=.image_sha256' '.image_sha256=.native_build_receipt_sha256' \
    '.native_build_receipt_sha256=.image_sha256' '.samples[0].sha256=.image_sha256' \
    '.rust_reference="reference"' '.pairs_per_process=2' '.processes=2' '.sanitized=true'; do
    jq "$mutation" original > "$original"
    jq --arg digest "$(sha "$original")" '.three_call_receipt_sha256=$digest' modern > timing
    reject
done
cp original "$original"
cp modern timing
for source in driver.input crc_reference.mkt; do
    cp "$source" saved
    printf x >> "$source"
    reject
    mv saved "$source"
done
for mutation in '1s/reference_/rust_/g' '2s/22250000$/0/'; do
    sed "$mutation" modern.csv > "$csv"
    jq --arg digest "$(sha "$csv")" '.one_call.files["process-0.csv"]=$digest' modern > timing
    reject
done
cp archived.csv "$csv"
cp modern.csv three-call/process-0.csv
jq --arg digest "$(sha modern.csv)" '.three_call.files["process-0.csv"]=$digest' base > timing
reject
echo 'Prepared library measurement controls passed'
