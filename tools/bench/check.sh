#!/bin/sh
# Fast protocol and fixture regressions, independent of solver installations.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd)
. "$root/tools/bench/run.sh"
bench_init 0 "$@"

refuse() {
    if "$@" > "$tmp/refused" 2>&1; then
        echo "Unexpected success from $*" >&2
        exit 1
    fi
}

[ "$("$clock" order 2)" = '[0,1]' ]
refuse "$clock" order 3
refuse "$clock" order 18446744073709551616
refuse "$clock" summary 10 0,0 20,10,20,40
refuse "$clock" summary 10 0,1 20,10,20,0
refuse "$clock" summary 10 0,1 20,10,20,
printf '20,10,20,40\n' > "$tmp/pairs"
"$clock" summary 10 0,1 "@$tmp/pairs" > "$tmp/stats"
jq -e '.exact_ns_per_item == 2 and .learned_ns_per_item == 2.5 and
       .median_paired_speedup == 1.25 and .learned_wins == 1 and
       .first_side == [0,1] and .paired_batch_ns == [[20,10],[20,40]]' "$tmp/stats" >/dev/null

jq -cn '
    {accepted:true,ranks:[1],native:{rows:1,repeats:10,pairs:2,paired_batch_ns:[[20,10],[20,40]],
      teacher_ns:2,candidate_ns:2.5,speedup:1.25}} as $attempt |
    {model:{trials:[{family:"affine",capacity:1,rank:1}],selected_trial:0},selected_attempt:0,
     attempts:[$attempt,$attempt]}' > "$tmp/tie"
"$clock" selection "$tmp/tie"
for change in '.selected_attempt = 1' '.attempts[0].native.speedup = 2' '.attempts[1].accepted = false'; do
    jq -c "$change" "$tmp/tie" > "$tmp/changed"
    refuse "$clock" selection "$tmp/changed"
done

bench_build "$root/examples/learn/bench/src"
"$driver" 0 > "$tmp/search"
"$driver" 1 > "$tmp/general"
# Pinned reference inputs and answers include duplicate search keys, the
# four missing-key distributions and every shuffled two-channel reading.
(
    cd "$tmp"
    shasum -a 256 -c <<'HASHES'
e588ee62b257bd9330d437d47ad5f6809b1acb003019a944c40d64e4b5cb50c1  search
62b893926b3d1be3902fa6e975c34bb4630c599b247fabccbbfd8a92e8134258  general
HASHES
)
bench_build "$root/examples/learn-minimize/scaling/bench/src"
"$driver" 1 20,640,20 9 11 > "$tmp/plan"
awk '{$1=$1; print}' "$tmp/plan" > "$tmp/normalized"
diff - "$tmp/normalized" <<'PLAN'
20 1 15 2000115 1024 2 5 1 4 0 3
640 9 11 64000911 2048 3 1 4 2 5 0
20 9 11 2000911 64 5 1 4 2 3 0
PLAN
refuse "$driver" 1 19 9 11
refuse "$driver" 1 20 25 11
refuse "$driver" 1 20 9 0
# Exact binary64 boundary values for the initial gap and all three hits.
"$driver" 2 256 4607182418800017408,4602678819172646912,4591870180066957722,4576918229304087675 > "$tmp/hits"
[ "$(awk '{$1=$1; print}' "$tmp/hits")" = '4 4 4 0 0 2 3 4' ]
refuse "$driver" 2 1 4607182418800017408,4602678819172646912
refuse "$driver" 2 64 4607182418800017408,0,4607182418800017408

# Exercise the report binder on synthetic verifier outputs, without making
# any claim about the independent machine proof or creating a proof archive.
bench_build "$root/formal/native/release/bench/src"
jq -cn '
    ("1"*64) as $id | {image_sha256:$id} as $part |
    {image:$id,core:"core",log:"log",short_log:"short",sweep:"standard",proof_directory:"test",
     proof:{preflight:$part,complete_frame:$part,crc64:$part,core_json_sha256:"core",
       crc64_progress:($part+{obligation_sha256:"crc"}),completion:($part+{checksum_termination_proof:"crc"})},
     benchmark_program:[($part+{build_log_sha256:"short"})],
     timings:($part+{sweep:"standard",cases:26,processes:2,samples_per_case:3,log_sha256:"log",
       paired_samples_per_clock:156,paired_wins:{thread:156,elapsed:155},medians_tied_or_faster_in_rust:[]})} |
    .short_timings=(.timings+{sweep:"short",cases:18,log_sha256:"short",paired_samples_per_clock:108,
       paired_wins:{thread:108,elapsed:108}})' > "$tmp/bundle"
"$driver" "$tmp/bundle" > "$tmp/bound"
# Nested whitespace, escaped delimiters and a full-width integer must
# survive the syntax check without passing through a floating-point value.
jq '.proof.note = "x } \" z"' "$tmp/bundle" |
    sed 's/"note":/"wide": 340282366920938463463374607431768211455, "note":/' > "$tmp/pretty"
"$driver" "$tmp/pretty" > "$tmp/clean"
grep -Fq '"wide":340282366920938463463374607431768211455,"note":"x } \" z"' "$tmp/clean"
for extra in '[1,]' '{"x":01}' '"\x00"' '1e+' '[true false]' '{"a":}' '[] null'; do
    { printf '{"extra":%s,' "$extra"; cut -c2- "$tmp/bundle"; } > "$tmp/malformed"
    refuse "$driver" "$tmp/malformed"
done
{ printf '{"extra":"\300\200",'; cut -c2- "$tmp/bundle"; } > "$tmp/malformed"
refuse "$driver" "$tmp/malformed"
for size in 0 1 55 56 63 64 65 119 120 127 128 129; do
    if [ "$size" = 0 ]; then : > "$tmp/bytes"; else head -c "$size" /dev/zero > "$tmp/bytes"; fi
    digest=$(shasum -a 256 < "$tmp/bytes")
    [ "$("$driver" "$tmp/bytes" --digest)" = "\"${digest%% *}\"" ]
done
jq -e '.completion and .short_timings.cases == 18 and .timings.cases == 26 and
       .benchmark_program[0].build_log_sha256 == "short"' "$tmp/bound" >/dev/null
for change in '.proof.crc64.image_sha256="wrong"' '.proof.completion.checksum_termination_proof="wrong"' \
    '.short_timings.image_sha256="wrong"' '.timings.paired_samples_per_clock=155' \
    '.benchmark_program=[]' '.benchmark_program[0].build_log_sha256="wrong"'; do
    jq -c "$change" "$tmp/bundle" > "$tmp/changed"
    refuse "$driver" "$tmp/changed"
done
echo "Benchmark protocol checks passed."
