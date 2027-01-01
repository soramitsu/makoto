#!/usr/bin/env bash
# Exercise the index, replay schedule and post-replay checks on small
# symbolic reports. No signed package, Lean or external witness is needed.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
temp=$(mktemp -d "${TMPDIR:-/tmp}/progress-index.XXXXXXXX")
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    check=$temp/target/debug/progress_index
else
    check=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$temp"
reject() {
    if "$check" "$1" . > partial 2> log || [ -s partial ]; then
        echo "accepted changed $1 evidence" >&2
        exit 1
    fi
}
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }
cp "$here/schedule.json" schedule
cp "$here/rules.json" rules
printf '_private' >image
echo '{"text":0,"symbols":[[0,8,40,0]],"functions":[[10],[20],[30],[40],[50]]}' >index
echo '[[0,10,0,4],[1,20,4,4],[2,30,8,4],[3,50,12,4]]' >ranges
cat >core <<'JSON'
{"fns":[{"name":{"module":"payload","name":"valid_utf8"}},
        {"name":{"module":"simdutf8","name":"valid_utf8"}},
        {"name":{"module":"payload","name":"get_prefix"}},
        {"name":{"module":"frame","name":"extend_crc_range"}}]}
JSON
"$check" plan . >plan
jq -e '(.parallel|length)==13 and (.serial|length)==38 and
       (.parallel | map(select(.[0]=="scalars"))) ==
       [["scalars","scalars/scalar-progress.json","scalar_progress",["$image","$raw","$stage/scalars","$scalar_replay"]]]' plan >/dev/null

# Exercise the native argv and report handoff on all 51 slots. Stage
# names with spaces and an optional replay argument remain single argv.
stage="$PWD/temporary proofs"
printf %s "$stage" >stage
mkdir "$stage"
: >replay
"$check" prepare . >prepared
cmp prepared plan
"$check" parallel . 6 >command
printf 'scalar_progress\0./image\0./core\0%s\0' "$stage/scalars" >expected
cmp expected command
printf '%s' "$PWD/replay archive" >replay
printf '{"leaves":["payload::get_prefix"]}' >catalog
reject prepare
mkdir -p 'replay archive/payload-get_prefix'
: >'replay archive/payload-get_prefix/ScalarProgress.lean'
"$check" prepare . >prepared
cmp prepared plan
"$check" parallel . 6 >command
printf '%s\0%s\0' --replay "$PWD/replay archive" >>expected
cmp expected command
for change in '.[3][2]="not_a_driver"' '.[2][1]="../out.json"' '.[1][3]=[]' '.[2][3][1]="a\u0000b"'; do
    jq "$change" "$here/schedule.json" >schedule
    reject plan
done
cp "$here/schedule.json" schedule
jq -r '.parallel[],.serial[] | select(.[1]!="") | .[1]' plan >receipts
while read -r file; do
    mkdir -p "$stage/${file%/*}"
    printf '{}' >"$stage/$file"
done <receipts
printf '{"entries":{"sha2::compress":{"pc":23},"second":{}}}' >"$stage/sha/stream-bounds.json"
printf '{"entries":{"second":{},"first":{}}}' >"$stage/sha/sha-entry-progress.json"
printf '{"entries":{"wide":{}}}' >"$stage/sha512-digest/sha512-digest-progress.json"
printf '{"entry":"last"}' >"$stage/sha512-final/sha512-final-progress.json"
printf '{"entry":"small"}' >"$stage/sha/finalize-progress.json"
printf '{"proof_directory":"proofs-run"}' >"$stage/guard-package/guards.json"
for phase in parallel serial; do
    jq -r --arg key "$phase" '.[$key]|keys[]' plan >jobs
    while read -r i; do
        "$check" "$phase" . "$i" >"command-$phase-$i"
        test -s "command-$phase-$i"
    done <jobs
done
test "$(cat compressor)" = '{"pc":23}'
test "$(cat utf8-only)" = '["simdutf8::valid_utf8"]'
test "$(cat available)" = '["first","last","second","sha2::compress","small","wide"]'
tr '\0' '\n' <command-serial-37 | grep -Fx "$stage/guard-package/proofs-run/update" >/dev/null
printf '{}' >containers
printf '{}' >sha_tests
printf '{"proof_directory":"proofs-run/../other"}' >"$stage/guard-package/guards.json"
reject collect
printf '{"proof_directory":"proofs-run"}' >"$stage/guard-package/guards.json"
"$check" collect . >jobs-checked
jq -e 'length==38 and .sha.entries["sha2::compress"].pc==23' jobs-checked >/dev/null
jq -e 'keys == ["flow","frames","linked","pairs","physical","registers","typed"]' observations >/dev/null
echo 'Checked 51 command bindings, scalar replay preflight, guard directories and all report handoffs'

sha=$(hash image)
cat >'with space' <<JSON
{"image_sha256":"$sha","entries":{"payload::valid_utf8":{"address":10,"max_instructions_including_ret":17}}}
JSON
printf '%s' "$PWD" > parent
echo '{"widths":{"file":"with space","sha256":"'"$(hash 'with space')"'"}}' >manifest
"$check" requests . >paths
printf '0\000%s\000' "$PWD/with space" >expected
cmp expected paths
printf '%s' "$PWD/with space" >report-0
"$check" sources . >references
printf '0\000\000' > expected
cmp expected references
"$check" index-subset . >summary
jq -e '.core_entries==4 and .core_entries_with_full_progress==1 and
       .compiler_generated_without_full_progress==["_private"] and (.proof_families_pending|length)==37' summary >/dev/null
reject index
echo changed >>'with space'
reject sources
reject index-subset

jq -n --arg hash "$sha" '
    ["acyclic","array_read","array_write","bounds","bulk","copies","crc16","crc64","empty",
     "encoder_array","encoder_seal","field","field_wrapper","frame_fixtures","frame_open","frame_seal",
     "frame_write","header","literal_fixtures","literal_format","literal_parse","scalars","sha","sha512_digest",
     "sha512_final","sha_closed","sha_entries","sha_finalizer","sha_fixtures","streaming_header",
     "streaming_range","text_assign","text_fixture","utf8","utf8_words","widths","writer_fixtures","writers"] |
    map({key:.,value:{image_sha256:$hash,entry:"payload::get_prefix",name:"payload::get_prefix",
                      pc:30,start:30,uniform:4,instruction_bound:22,whole_instruction_bound:55,
                      complete_instruction_bound:7}}) | from_entries |
    .crc64 += {entry_address:30,helper:"_private",address:40} |
    .utf8 += {entries:["payload::valid_utf8","simdutf8::valid_utf8"],
              name:"simdutf8::valid_utf8",start:20,payload_start:10} |
    .utf8_words += {linear_bound:{scale:3,constant:2}} |
    .streaming_header.entries.extend_crc_range={entry:50,bound:60} |
    .bounds.local.entry_bounds._private=77 |
    .sha.sites=[{caller:"payload::get_prefix",compressor_pc:30}]
' >full
cp full checked
"$check" coverage . >summary
jq -e '.core_entries_with_full_progress==4 and .compiler_generated_entries_with_full_progress==1 and
       (.full_entry_proofs["payload::get_prefix"]|length)>1 and
       .local_instruction_bounds._private==77 and .sha_byte_phases_including_callees==[30]' summary >/dev/null
grep -q 55340232221128654847 summary
for change in 'del(.utf8)' '.utf8.entries=[]' '.bounds.local.entry_bounds.bad=7' \
              '.sha.sites[0].caller="_private"' '.field.image_sha256="changed"' '.array_read.pc=10' \
              'del(.streaming_header.entries)' '.extra=.sha' '.crc64.helper="missing"'; do
    jq "$change" full >checked
    reject coverage
done
cp full checked
printf %s proofs-fixture >generation
jq -n --arg hash "$sha" '
    {flow:{entries:5,words:42},linked:{guarded_entries:2},typed:{entries:{a:1,b:2},typed_variants:3,domain:"test"},
     registers:{image_sha256:$hash,routines:[1,2,3,4,5],counts:{tail_calls:0,saved:2,restored:1,returns:5}},
     pairs:{image_sha256:$hash,save:2,restore:1},physical:{image_sha256:$hash},
     frames:{image_sha256:$hash,entries:5,tail_calls:0,direct_calls:7,domain:"body"}}
' >complete
cp complete observations
"$check" fresh . >report
jq -e '.return_addresses.saves==2 and .failure_exclusion.words==42' report >/dev/null

# Exercise the launcher with synthetic worker boundaries. Preserve the
# actual native command planner and full joined receipt validation.
(
    export TEST_PROGRESS="$PWD"
    mkdir -p driver/progress_index sha_wrappers
    cp "$here/../library_progress.sh" driver/
    cp "$here"/{rules,schedule}.json driver/progress_index/
    jq '.fns += [{"name":{"module":"sha2","name":"compress"}}]' core >demo-core
    jq '.functions += [[60]]' index >demo-index
    jq '. += [[4,60,16,4]]' ranges >demo-ranges
    jq '.sha.entries["sha2::compress"]={pc:60,instructions_including_ret:12} |
        .sha_entries.entries={} | .sha512_digest.entries={}' full >demo-full
    jq '.flow.entries=6 | .frames.entries=6 | .registers.routines+=[6]' complete >demo-guards
    jq -r '.parallel[],.serial[] | select(.[1]!="") | "\(.[0]) \(.[1])"' plan >outputs
    while IFS=' ' read -r name file; do
        if [ -z "$file" ]; then continue; fi
        case "$name" in
            @guard_run) printf '{"proof_directory":"proofs-run"}' ;;
            @*) jq --arg k "${name#@}" '.[$k]' demo-guards ;;
            *) jq --arg k "$name" '.[$k]' demo-full ;;
        esac >"$stage/$file"
    done <outputs
    cat >reader <<'EOF'
#!/bin/sh
cat "$TEST_PROGRESS/demo-$1"
EOF
    cat >worker <<'EOF'
#!/bin/sh
set -eu
printf '%s\n' "${0##*/}" >>"$TEST_PROGRESS/executed"
if [ "${0##*/}" = composition.sh ]; then test "$1" = --closed; fi
if [ "${STOP_JOB:-}" = "${0##*/}" ]; then exit 1; fi
if [ "${0##*/}" = array_read_progress.sh ]; then
    for path in "$@"; do
        case "$path" in
            */proofs-*/array-read) cp -R "$TEST_PROGRESS/temporary proofs/." "${path%/*}/" ;;
        esac
    done
fi
printf '{}\n'
EOF
    chmod +x reader worker
    jq -r '.parallel[],.serial[] | .[2]' plan | sort -u >tools
    while read -r tool; do
        case "$tool" in
            closed_calls) ln -s ../worker driver/composition.sh ;;
            sha_tests) ln -s ../worker sha_wrappers/check.sh ;;
            *) ln -s ../worker "driver/$tool.sh" ;;
        esac
    done <tools
    export MAKOTO_IMAGE_READER="$PWD/reader" MAKOTO_PROGRESS_INDEX="$check" PYTHON="$PWD/worker"
    bash driver/library_progress.sh image demo-core 'release outputs' >/dev/null
    test "$(wc -l <executed)" -eq 51
    test "$(grep -Fcx composition.sh executed)" -eq 1
    target=$(jq -er '.proof_directory' 'release outputs/progress.json')
    cmp 'release outputs/progress.json' "release outputs/$target/progress.json"
    jq -e '.core_entries_with_full_progress==5 and .return_addresses.entries==6' 'release outputs/progress.json' >/dev/null
    for fail in fields.sh composition.sh return_sites.sh; do
        if STOP_JOB=$fail bash driver/library_progress.sh image demo-core failed >/dev/null 2>&1; then exit 1; fi
        test -z "$(ls -A failed)"
    done
)

for change in '.flow.entries=4' '.linked.guarded_entries=1' '.pairs.save=4' '.frames.tail_calls=1' \
              '.physical.image_sha256="wrong"' '.registers.routines=[]'; do
    jq "$change" complete >observations
    reject fresh
done
sed 's/extend_crc_range/other/' core >changed
mv changed core
"$check" plan . >plan
jq -e '(.serial|length)==36 and all(.serial[];.[0]|startswith("streaming_")|not)' plan >/dev/null
reject coverage
echo 'Checked partial and complete progress, both schedules, family addresses, guard and return evidence'
