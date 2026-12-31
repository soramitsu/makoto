#!/bin/sh
# Exercise both release binders without the private proof archive. The
# synthetic decoder observations below test binding and transfer only.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/release-bindings.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for package in encoder equivalence; do
    mkdir "$tmp/$package"
    cp -R "$here/$package/Kamotsu.toml" "$here/$package/src" "$tmp/$package/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$package" build
done
binder=$tmp/encoder/target/debug/encoder_binding
transfer=$tmp/equivalence/target/debug/proof_transfer
cd "$tmp"
sha() { shasum -a 256 | cut -d ' ' -f 1; }
core_id() { { printf 'makoto.core.v1\000'; printf '%s' "$(cat "$1")"; } | sha; }
program() {
    "$binder" program candidate library consumer program.goal program.info library.goal library.info standard.log
}
contracts() { "$binder" contracts original library preflight crc progress frame traces; }
check_transfer() { "$transfer" transfer; }
archive() { "$transfer" archive; }

# Replace exactly one file, check the exit code and (where available)
# require the expected diagnostic. A crash must never count as rejection.
cases=0
reject() {
    mv "$2" saved
    mv wrong "$2"
    code=0
    "$1" > discarded 2> diagnostic || code=$?
    mv saved "$2"
    if [ "$code" != 1 ] || { [ -n "$3" ] && ! grep -Fq -- "$3" diagnostic; }; then
        echo "wrong verdict for $1 with changed $2, expected $3 (exit $code)" >&2
        cat diagnostic >&2
        exit 1
    fi
    cases=$((cases + 1))
}
mutate() {
    jq "$4" "$2" > wrong
    reject "$1" "$2" "$3"
}

# Minimal load-command layout. The 16 test bytes start at offset 96.
# The UUID, local function number and signature are allowed to differ.
put() { printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
# Each field fits in the low byte of a little-endian 32-bit word.
words() {
    offset=$1
    shift
    for byte do
        put original "$offset" "$(printf '\\0%03o' "$byte")"
        offset=$((offset + 4))
    done
}
dd if=/dev/zero of=original bs=160 count=1 2>/dev/null
words 12 2 3 64                 # MH_EXECUTE, three load commands
words 32 27 24                  # LC_UUID
words 56 29 16 144 16           # LC_CODE_SIGNATURE
words 72 2 24 112 1 128 16      # LC_SYMTAB
put original 96 'encoder-CRC-test'
words 112 1 14                  # local N_SECT symbol, name at 128 + 1
put original 129 '_mk_fn17'
cp original candidate
put candidate 40 'U'
put candidate 136 '8'
put candidate 144 'S'
original_hash=$(sha < original)
candidate_hash=$(sha < candidate)
cat > original.model <<'JSON'
{"bindings":[[4128,"_bzero",1,0]],"entries":{"_makoto_encode_prepared":[4096]},
 "crc_table":4104,"text_address":4096,"text_offset":96,"text_size":16,
 "link_offset":112,"link_size":48,"sections":[{"backed":true},{"backed":false}]}
JSON
cp original.model candidate.model
echo '{"package":"norito"}' > library
cp library prior.library
cat > consumer <<'JSON'
{"fns":[
  {"name":{"module":"main","name":"encode_prepared"},"public":true,
   "params":[{"mode":"RefMut"},{"mode":"Ref"},{"mode":"Ref"},{"mode":"Value"}],
   "body":[{"kind":{"Call":{"callee":{"Fn":1}}}},{"kind":{"Call":{"callee":{"Fn":2}}}},
           {"kind":{"Call":{"callee":{"Fn":3}}}}]},
  {"name":{"module":"encoder","name":"start"}},
  {"name":{"module":"encoder","name":"write_text"}},
  {"name":{"module":"encoder","name":"seal"}}]}
JSON
# A typed benchmark may have wide literals and escaped field names.
# Reject duplicates in nested objects before the independent observer.
printf '{"core":[{"wide":18446744073709551615}]}' > unique
"$binder" checked unique | cmp unique -
"$binder" pretty unique | grep -q '18446744073709551615'
printf '%s' '{"core":[{"name":"x","\u006eame":"y"}]}' > repeated
for mode in checked pretty; do
    if "$binder" "$mode" repeated >partial 2>error || [ -s partial ]; then exit 1; fi
done
for file in program library prior.library; do
    echo 'test proposition' > "$file.goal"
    echo '{"entry":4096}' > "$file.info"
done
id=$(core_id consumer)
printf '(Core sha256:%s)\n(Core sha256:%s)\nBenchmark executable SHA-256 %s\n' \
    "$id" "$id" "$candidate_hash" > standard.log
program > bound
"$binder" encoder candidate library consumer program.goal program.info library.goal library.info > no_log
jq -e --slurpfile no_log no_log --arg id "$id" --arg lib "$(core_id library)" \
    --arg image "$candidate_hash" --arg log "$(sha < standard.log)" --arg goal "$(sha < library.goal)" '
    del(.build_log_sha256) == $no_log[0] and .build_log_sha256 == $log and
    .image_sha256 == $image and .preflight_proposition_sha256 == $goal and
    .benchmark_core == ("sha256:" + $id) and .library_core == ("sha256:" + $lib) and
    .entry_calls == ["encoder::start","encoder::write_text","encoder::seal"]' bound >/dev/null

for file in library.goal library.info program.goal program.info; do
    echo changed > wrong
    reject program "$file" preflight
done
: > wrong
reject program standard.log 'build log'
sed '/^Benchmark/d' standard.log > wrong
reject program standard.log 'build log'
cat standard.log standard.log > wrong
reject program standard.log 'build log'
{ cat standard.log; echo "(Core sha256:$original_hash)"; } > wrong
reject program standard.log 'build log'
sed "s/$id/$original_hash/g" standard.log > wrong
reject program standard.log 'build log'
for mutation in '.fns[0].public = false' '.fns[0].params[0].mode = "Ref"' \
    'del(.fns[0].body[1])' '.fns[0].body |= reverse' '.fns[0].body += [.fns[0].body[0]]' \
    '.fns += [.fns[0]]' '.fns[1].name.module = "other"' '.fns[0].name.name = "stale"' \
    '.fns[0].params += [.fns[0].params[0]]' '.fns[0].body[1].kind.Call.callee.Fn = 30'; do
    mutate program consumer ABI "$mutation"
done

# Cover eight successful caller paths and the two rejected preflight paths.
jq -n --arg image "$original_hash" '{image_sha256:$image}' > crc
jq '.max_steps_to_partition = {"bad-alignment":34,"short-or-oversize":88}' crc > preflight
jq --arg goal "$(sha < library.goal)" '.obligation_sha256 = $goal' crc > progress
jq -n '
  def path($full; $pad; $calls; $steps):
    {nonempty:$full,padded:$pad,caller_instructions:$steps,crc_calls:$calls,
     zero_calls:(if $pad then 1 else 0 end)};
  {empty:path(false;false;1;10), "empty-padded":path(false;true;1;11),
   small:path(true;false;2;12), "small-padded":path(true;true;2;13),
   medium:path(true;false;2;14), "medium-padded":path(true;true;2;15),
   large:path(true;false;2;16), "large-padded":path(true;true;2;17),
   "bad-alignment":path(false;false;0;20), "short-or-oversize":path(false;false;0;22)}' > traces
jq 'to_entries|map([.key,.value.nonempty,.value.padded,.value.caller_instructions,
                        .value.crc_calls,.value.zero_calls])' traces > rows
"$binder" traces rows > observed
jq -e --slurpfile t traces '.==$t[0]' observed >/dev/null
for change in '.[1][0]=.[0][0]' '.[1][0]="other"' 'del(.[1])' 'del(.[2][5])'; do
    jq "$change" rows > changed
    if "$binder" traces changed >partial 2>error || [ -s partial ]; then exit 1; fi
done
jq --slurpfile t traces '.partitions = ($t[0] | map_values(.caller_instructions)) |
    .property = "test contract" | .domain = "test domain"' crc > frame
contracts > contract
jq -e --arg lib "$(sha < library)" --arg image "$original_hash" --slurpfile t traces '
    .core_json_sha256 == $lib and .completion.image_sha256 == $image and
    .completion.checksum_termination_proof == .crc64_progress.obligation_sha256 and
    (.completion.partitions | length) == 10 and
    (.completion.partitions | to_entries | all(.[];
      .value.crc_calls == $t[0][.key].crc_calls and
      .value.darwin_bzero_calls == $t[0][.key].zero_calls and
      .value.caller_instructions_at_most == ($t[0][.key].caller_instructions +
        ({"bad-alignment":34,"short-or-oversize":88}[.key] // 0))))' contract >/dev/null
cp candidate wrong
reject contracts original 'different images'
for file in preflight crc progress frame; do
    mutate contracts "$file" 'different images' '.image_sha256 = ("0" * 64)'
done
echo '{bad' > wrong
reject contracts preflight 'different images'
for label in small-padded bad-alignment; do
    mutate contracts traces 'encoder paths' "del(.[\"$label\"])"
    mutate contracts frame 'encoder paths' "del(.partitions[\"$label\"])"
done
for field in crc_calls zero_calls caller_instructions nonempty padded; do
    case $field in nonempty|padded) value=false ;; *) value=0 ;; esac
    mutate contracts traces 'encoder paths' ".[\"medium-padded\"].$field = $value"
done
mutate contracts traces 'encoder paths' '.extra = .empty'
# Preserve the full u64 literal even on jq builds using floating-point numbers.
sed 's/"caller_instructions": 20/"caller_instructions": 18446744073709551614/' traces > wrong
reject contracts traces 'encoder paths'
mutate contracts progress '' '.obligation_sha256 = ("Z" * 64)'
test "$cases" -eq 37

# Transfer the prior proof across the three permitted byte differences
# above. Bind each timing log to the candidate and each claim to the prior.
jq '.proof_directory = "proofs-test"' contract > prior
printf '%s' "$(sha < prior)" > expected
echo '"proofs-test/report.json"' > name
echo 'short sweep' > short.log
for sweep in standard short; do
    jq -n --arg image "$candidate_hash" --arg log "$(sha < "$sweep.log")" --arg sweep "$sweep" \
        '{image_sha256:$image,log_sha256:$log,sweep:$sweep}' > "$sweep.json"
done
jq --arg hash "$(sha < short.log)" '
    [{log:"standard.log",program:.,rust:"reference"},
     {log:"short.log",program:(.build_log_sha256 = $hash),rust:"reference"}]' bound > builds
test "$(archive)" = proofs-test
check_transfer > transferred
jq -e --arg prior "$original_hash" --arg next "$candidate_hash" --slurpfile c contract '
    .reference_image_sha256 == $prior and .image_sha256 == $next and
    .different_file_bytes == 3 and .identical_file_backed_sections == 1 and
    .identical_executable_instruction_bytes == 16 and .same_dynamic_bindings == 1 and
    .mutation_controls == ["_makoto_encode_prepared","_mk_crc64_byte","_bzero"] and
    .completion_partitions == $c[0].completion.partitions and .rust_reference == "reference"' \
    transferred >/dev/null
echo stale > wrong
reject archive expected 'reference report'
# Recompute the digest here to reach the independent directory/claim checks.
cp expected pinned
printf '%s' '{"proof_directory":"proofs-test","nested":{"a":1,"\u0061":2}}' > wrong
printf '%s' "$(sha < wrong)" > expected
reject archive prior 'reference report'
jq '.proof_directory = "../other"' prior > wrong
printf '%s' "$(sha < wrong)" > expected
reject archive prior 'proof directory'
for claim in preflight crc64 crc64_progress complete_frame completion; do
    jq --arg key "$claim" '.[$key].image_sha256 = "wrong"' prior > wrong
    printf '%s' "$(sha < wrong)" > expected
    reject check_transfer prior 'reference proof'
done
mv pinned expected
echo changed > wrong
reject check_transfer prior.library 'reference proof'
for offset in 32 96 104 116 129; do
    cp candidate wrong
    put wrong "$offset" X
    reject check_transfer candidate 'linked executable'
done
mutate check_transfer candidate.model 'loaded model' '.bindings[0][1] = "_memcpy"'
for file in prior.library.goal prior.library.info library.goal library.info; do
    echo changed > wrong
    reject check_transfer "$file" preflight
done
for mutation in '[]' '. + .' '.[0].log = "unknown"' '.[1].rust = "other"' \
    '.[1].program.image_sha256 = "wrong"' '.[0].program.preflight_proposition_sha256 = "wrong"' \
    '.[1].program.build_log_sha256 = "wrong"'; do
    mutate check_transfer builds preflight "$mutation"
done
for file in standard.json short.json; do
    for mutation in '.image_sha256 = "wrong"' '.log_sha256 = "wrong"' '.sweep = "other"'; do
        mutate check_transfer "$file" 'timing report' "$mutation"
    done
done
check_transfer >/dev/null
echo "Release binders rejected $cases mutations"
