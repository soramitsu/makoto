#!/bin/sh
# Compare native runs of the pinned Arm emulator C from two Sail revisions
# with the reference recording of the retail call. The inputs of the model
# are computed from the pinned link and seed. An archive is read as data.
# --controls checks the readers on the small inputs of regenerated_branches
# and opens no recording.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: regenerated_run.sh --controls'
    echo '       regenerated_run.sh --evidence DIR --profile snapshot|regenerated'
    echo '           --mode callers|tail|segments|continuous [--jobs N] [--unicorn-sdk DIR]'
    echo '           (--archive DIR | --out NEW-DIR --model FILE --runtime DIR --gmp DIR)'
    echo '       regenerated_run.sh --compare --evidence DIR --archive DIR (--out NEW-FILE | --check FILE)'
    echo '           [--unicorn-sdk DIR]'
    echo '       regenerated_run.sh --observe-continuous EVIDENCE ROOT WORK measured|saved'
    echo 'The Unicorn folder holds include and lib. It can also be set in UNICORN_SDK.'
}
refuse() { usage >&2; echo "regenerated_run.sh: error: $1" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
case ${1:-} in --help|-h) usage; exit 0 ;; esac
task=run sdk=${UNICORN_SDK:-}
evidence='' archive='' out='' check='' mode='' profile='' jobs=1 model='' runtime='' gmp=''
case ${1:-} in
--controls)
    [ "$#" = 1 ] || refuse '--controls takes no other option'
    task=controls
    shift ;;
--compare) task=compare; shift ;;
--observe-continuous)
    task=observe
    [ "$#" = 5 ] || { echo 'bad observation request' >&2; exit 1; }
    case $5 in measured|saved) ;; *) echo 'bad observation request' >&2; exit 1 ;; esac
    evidence=$(absolute "$2")
    root=$(absolute "$3")
    folder=$(absolute "$4")
    mode=$5
    shift 5 ;;
esac
while [ "$#" -gt 0 ]; do
    case $1 in
    --help|-h) usage; exit 0 ;;
    --*=*) name=${1%%=*} value=${1#*=}; shift ;;
    --*) [ "$#" -gt 1 ] || refuse "expected a value for $1"; name=$1 value=$2; shift 2 ;;
    *) refuse "unexpected argument $1" ;;
    esac
    [ -n "$value" ] || refuse "expected a value for $name"
    case $task$name in
    *--evidence) evidence=$(absolute "$value") ;;
    *--archive) archive=$(absolute "$value") ;;
    *--out) out=$(absolute "$value") ;;
    *--unicorn-sdk) sdk=$(absolute "$value") ;;
    compare--check) check=$(absolute "$value") ;;
    run--mode) mode=$value ;;
    run--profile) profile=$value ;;
    run--jobs) jobs=$value ;;
    run--model) model=$(absolute "$value") ;;
    run--runtime) runtime=$(absolute "$value") ;;
    run--gmp) gmp=$(absolute "$value") ;;
    *) refuse "unexpected argument $name" ;;
    esac
done
case $task in
compare)
    if [ -z "$evidence" ] || [ -z "$archive" ]; then refuse '--evidence and --archive are required'; fi
    if [ -n "$out" ] && [ -n "$check" ]; then refuse 'choose --out or --check'; fi
    [ -n "$out$check" ] || refuse 'choose --out or --check'
    if [ -n "$out" ] && { [ -e "$out" ] || [ -L "$out" ]; }; then refuse 'choose a new output file'; fi ;;
run)
    [ -n "$evidence" ] || refuse '--evidence is required'
    case $mode in callers|tail|segments|continuous) ;; *) refuse 'choose a --mode' ;; esac
    case $profile in snapshot|regenerated) ;; *) refuse 'choose a --profile' ;; esac
    if [ -n "$archive" ] && [ -n "$out" ]; then refuse 'choose --archive or --out'; fi
    [ -n "$archive$out" ] || refuse 'choose --archive or --out'
    if [ -n "$archive" ] && [ -n "$model$runtime$gmp" ]; then refuse 'archive mode takes no build inputs'; fi
    if [ -n "$out" ]; then
        for value in "$model" "$runtime" "$gmp"; do
            [ -n "$value" ] || refuse 'a fresh run requires --model --runtime --gmp'
        done
        [ ! -e "$out" ] || refuse '--out must be a new directory'
    fi
    case $jobs in ''|*[!0-9]*|0*) jobs=0 ;; esac
    if [ "$jobs" -lt 1 ] || { [ "$mode" = continuous ] && [ "$jobs" != 1 ]; }; then
        refuse 'use positive --jobs for segmented runs and one for continuous'
    fi ;;
esac
if [ "$task" != controls ] && [ -z "$sdk" ]; then refuse 'supply --unicorn-sdk or UNICORN_SDK'; fi
. "$here/proof_host.sh"
. "$here/branch_host.sh"
. "$here/model_probe.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT

if [ "$task" != controls ]; then
    . "$here/segment_host.sh"
    . "$here/retail_host.sh"
fi
# measured compiles the model with its observer and runs it.
measured() {
    native=$work/native
    mkdir "$native" "$out"
    gmp=$(CDPATH='' cd -- "$gmp" && pwd -P)
    probe_model "$model" "$native/armv9.c" "$profile"
    kind=segmented
    [ "$mode" != continuous ] || kind=continuous
    probe_observer "$native" "$runtime" "$profile" "$kind"
    probe_digests "$native" "$work/files"
    probe_object "$native" "$native/armv9.c" "$gmp"
    probe_steps "$native" "$gmp" "$kind"
    object=$(probe_digest "$native/armv9.o")
    program=$(probe_digest "$native/sail-steps")
    jq -acS --arg object "$object" --arg program "$program" \
        '{inputs: ., object_sha256: $object, executable_sha256: $program}' "$work/files" >"$work/build"
    branch_answer "$work/pretty" proof_archive pretty "$work/build"
    cp "$work/pretty" "$out/build.json"
    retail_execute "$native/sail-steps" "$out/run" "$mode" "$jobs"
}
case $task in
observe)
    retail_trial "$evidence"
    if [ "$mode" = measured ]; then
        echo 'Starting integrated continuous run'
        retail_execute "$folder/input/sail-steps" "$root/run" continuous 1
    fi
    echo '{}' >"$work/none"
    retail_verify "$root/run" continuous regenerated "$work/none" "$work/report"
    retail_versions regenerated "$work/versions"
    branch_answer "$work/first" proof_archive pretty "$work/versions"
    branch_answer "$work/second" proof_archive pretty "$work/report"
    set -C
    cat "$work/first" >"$folder/versions"
    cat "$work/second" >"$folder/stats"
    set +C
    finished=yes
    exit 0 ;;
compare)
    retail_trial "$evidence"
    retail_hashes segmented "$work/hashes0"
    retail_hashes continuous "$work/hashes1"
    jq -c .sha256 "$work/trial/plan" >"$work/list"
    cat "$work/hashes0" "$work/hashes1" >>"$work/list"
    for profile in snapshot regenerated; do
        retail_versions "$profile" "$work/versions"
        for mode in segments continuous; do
            name=$mode
            [ "$profile" = regenerated ] || name=snapshot-$mode
            echo "Checking $name"
            retail_verify "$archive/$name/run" "$mode" "$profile" "$work/versions" "$work/report"
            cat "$work/report" >>"$work/list"
        done
    done
    jq -acjs . "$work/list" >"$work/recordings"
    if [ -n "$out" ]; then set -- --out "$out"; else set -- --check "$check"; fi
    proof_call "$work/answer" regenerated_branches compare "$archive" "$@" "$work/recordings"
    cat "$work/answer"
    finished=yes
    exit 0 ;;
run)
    echo 'Replaying schedule, source ledger, Unicorn and pinned reference'
    retail_trial "$evidence"
    if [ -n "$out" ]; then
        measured
        note='Fresh native execution.'
    else
        note='Recording consistency only.'
    fi
    retail_versions "$profile" "$work/versions"
    retail_verify "$out$archive/run" "$mode" "$profile" "$work/versions" "$work/report"
    branch_answer "$work/pretty" proof_archive pretty "$work/report"
    if [ -n "$out" ]; then cp "$work/pretty" "$out/report.json"
    else
        branch_file "$work/saved" "$archive/report.json" 1048576 'invalid report'
        cmp -s "$work/saved" "$work/pretty" || proof_die 'unexpected recorded result'
    fi
    echo "$note"
    steps=$(jq .steps "$work/report")
    starts=$(jq '.observations | length' "$work/report")
    last=$(jq -r '.observations[-1].final' "$work/report")
    bytes=$(jq .packet_bytes "$work/report")
    runs=runs
    [ "$starts" != 1 ] || runs=run
    echo "Checked $(retail_grouped "$steps") steps in $starts independently initialized $runs. Last kind $last."
    echo "Matched $(retail_grouped "$bytes") bytes of original instruction records."
    finished=yes
    exit 0 ;;
esac
# Find every reader first. A missing tool must not pass for a refusal.
for name in proof_archive path_controls regenerated_branches run_records sail_snapshot; do proof_reader "$name"; done
data=$work/data
root=$data/root
mkdir "$root" "$root/run" "$root/0" "$root/1" "$root/32"

# call OUTPUT MODE ARGUMENT... runs one reader of the branch package.
call() { reply=$1; shift; proof_call "$reply" regenerated_branches "$@"; }
records() { reply=$1; shift; proof_call "$reply" run_records "$@"; }

# octets FILE FILTER [JQ-ARGUMENT...] writes the listed byte values.
octets() {
    file=$1 filter=$2
    shift 2
    octal=$(jq -j "$@" "$filter | .[] | \"\\\\0\\(. / 64 | floor)\\(. / 8 | floor % 8)\\(. % 8)\"" "$work/stimuli")
    printf '%b' "$octal" >"$file"
}
# words FILE FILTER [JQ-ARGUMENT...] writes little-endian 32-bit words.
words() {
    file=$1 filter=$2
    shift 2
    octets "$file" "[$filter | .[] | (., . / 256, . / 65536, . / 16777216) | floor % 256]" "$@"
}
listed() { od -An -v -tu1 "$1" | jq -sc .; }
digest() { probe_digest "$1"; }
pretty() { branch_answer "$2" proof_archive pretty "$1"; }
size() { wc -c <"$1" | tr -d ' '; }
# flip FILE OFFSET MASK changes one byte.
flip() {
    old=$(od -An -tu1 -j"$2" -N1 "$1")
    printf '%b' "$(printf '\\0%03o' $((old ^ $3)))" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}
# sizes FILE PIECE... writes 64-bit lengths.
sizes() {
    file=$1
    shift
    : >"$file"
    for piece; do
        n=$(size "$piece")
        printf '%b' "$(printf '\\0%03o\\0%03o' $((n % 256)) $((n / 256)))\0000\0000\0000\0000\0000\0000" >>"$file"
    done
}

echo '[]' >"$work/facts"
echo '[]' >"$work/replies"
fact() { jq -c --argjson v "$1" '. + [$v]' "$work/facts" >"$work/next"; mv "$work/next" "$work/facts"; }
# refusal COMMAND... keeps the reason, or null if the command succeeds.
refusal() {
    branch_attempt "$@" >"$work/tmp/ignored" 2>"$work/tmp/why"
    if [ "$outcome" = 0 ]; then echo null >"$work/tmp/reason"
    else jq -Rsc 'rtrimstr("\n")' "$work/tmp/why" >"$work/tmp/reason"; fi
    jq -c --slurpfile v "$work/tmp/reason" '. + $v' "$work/replies" >"$work/next"
    mv "$work/next" "$work/replies"
}

# instrument FILE wraps the two byte accessors of the Sail runtime.
instrument() {
    for site in 'uint64_t read_mem(uint64_t address)' 'void write_mem(uint64_t address, uint64_t byte)'; do
        # Status 1 of grep means no match. Every other failure ends the run.
        LC_ALL=C grep -Fo "$site" "$1" >"$work/tmp/sites" || [ "$?" = 1 ] || exit 1
        count=$(wc -l <"$work/tmp/sites") || exit 1
        [ "$((count))" = 1 ] || proof_die "changed observation site $site"
    done
    proof_call "$work/tmp/instrumented" sail_snapshot instrument "$1"
}

call "$work/stimuli" stimuli
get() { jq -c "$@" "$work/stimuli"; }

# Decode four transfers, then two instructions without a unique target.
echo '[]' >"$work/actions"
i=0
while [ "$i" -lt "$(get '.transfers | length')" ]; do
    words "$data/transfer" '.transfers[$i]' --argjson i "$i"
    if [ "$i" -lt 4 ]; then
        call "$work/tmp/action" actions "$data/transfer"
        jq -c --slurpfile v "$work/tmp/action" '. + $v[0]' "$work/actions" >"$work/next"
        mv "$work/next" "$work/actions"
    else
        refusal call "$work/tmp/action" actions "$data/transfer"
    fi
    i=$((i+1))
done
fact "$(cat "$work/actions")"

# A call, a conditional fallthrough, a direct branch and a return.
words "$data/code" .code
words "$data/pcs" '[0,4,8,12]'
words "$data/stop" '[1073741824,3]'
call "$work/states" samples "$data/code" "$data/stop" "$data/pcs"
proof_split "$work/states" "$work/tmp/taken" "$work/both"
half=$(($(size "$work/both") / 2))
head -c "$half" "$work/both" >"$work/prior"
tail -c "$half" "$work/both" >"$work/recent"
fact "[$(listed "$work/prior"),$(listed "$work/recent"),$(cat "$work/tmp/taken")]"
words "$data/skipped" '[0,8]'
refusal call "$work/tmp/reply" samples "$data/code" "$data/stop" "$data/skipped"
words "$data/zeros" '[0,0,0,0]'
refusal call "$work/tmp/reply" samples "$data/zeros" "$data/stop" "$data/skipped"

# Join five separate captures. An altered restart must be refused.
stitch() {
    sizes "$data/lengths" "$@"
    cat "$@" >"$data/joined"
    call "$1.stitched" stitch "$data/lengths" "$data/joined"
}
set --
while [ "$#" -lt "$(get '.pieces | length')" ]; do
    octets "$data/piece$#" '.pieces[$i]' --argjson i "$#"
    set -- "$@" "$data/piece$#"
done
stitch "$@"
proof_split "$data/piece0.stitched" "$work/tmp/changes" "$work/merged"
: >"$data/nothing"
call "$work/tmp/empty" stitch "$data/nothing" "$data/nothing"
proof_split "$work/tmp/empty" "$work/tmp/none" "$work/tmp/rest"
fact "[$(listed "$work/merged"),$(cat "$work/tmp/changes"),$(listed "$work/tmp/rest"),$(cat "$work/tmp/none")]"
i=0
while [ "$i" -lt "$(get '.restarts | length')" ]; do
    octets "$data/restart" '.restarts[$i]' --argjson i "$i"
    refusal stitch "$@" "$data/restart"
    i=$((i+1))
done

# The Lean partition has 33 pieces, not one.
partition() {
    probe_pinned "$work/tmp/module" "$here/BranchSegments.lean" 1048576 \
        3d242f8c4c4a35fb6ca42c0a7af5235ff359845e628f7e53bf3c6005bfe221cd
    records "$work/tmp/cuts" cuts "$work/tmp/module" "$1" "$2"
}
printf '{"segments":[{"steps":4,"stop":13958643712}]}' >"$data/plan"
printf '[{"steps":4}]' >"$data/rows"
refusal partition "$data/plan" "$data/rows"

# Compare continuous and segmented samples of both models.
octets "$data/old" '.profiles[0]'
octets "$data/new" '.profiles[1]'
head -c 4 "$data/new" >"$data/first"
octets "$data/second" '[11,4,10]'
align() {
    profile=$1 live=$2
    shift 2
    sizes "$data/lengths" "$@"
    cat "$@" >"$data/joined"
    call "$work/tmp/aligned" aligned "$profile" "$data/lengths" "$data/joined" "$live"
}
align regenerated "$data/new" "$data/first" "$data/second"
changed=$(jq -c '[.changed_fallthroughs, .continuous_kind_samples]' "$work/tmp/aligned")
head -c 4 "$data/old" >"$data/third"
tail -c +4 "$data/old" >"$data/fourth"
align snapshot "$data/old" "$data/third" "$data/fourth"
last=$(jq -c .last "$work/tmp/aligned")
call "$work/tmp/reply" difference "$data/old" "$data/new"
fact "$(jq -nc --argjson a "$changed" --argjson b "$last" --argjson c "$(cat "$work/tmp/reply")" '$a + [$b, $c]')"
short=$(($(size "$data/old") - 1))
head -c "$short" "$data/old" >"$data/changed"
refusal call "$work/tmp/reply" difference "$data/changed" "$data/new"
{ cat "$data/old"; printf '\000'; } >"$data/changed"
refusal call "$work/tmp/reply" difference "$data/changed" "$data/new"
{ head -c 1 "$data/old"; printf '\000'; tail -c +3 "$data/old"; } >"$data/changed"
refusal call "$work/tmp/reply" difference "$data/changed" "$data/new"
{ head -c "$short" "$data/old"; printf '\030'; } >"$data/changed"
refusal call "$work/tmp/reply" difference "$data/changed" "$data/new"
refusal align snapshot "$data/old" "$data/first" "$data/second"
{ cat "$data/first"; printf '\004\012'; } >"$data/changed"
refusal align regenerated "$data/changed" "$data/first" "$data/second"
cat "$data/first" "$data/second" >"$data/whole"
refusal align regenerated "$data/whole" "$data/first" "$data/second"
printf '\013\017' >"$data/changed"
refusal align regenerated "$data/changed" "$data/changed"

# Read branch captures and a build record again as data.
cp "$data/first" "$root/0/branches.bin"
cp "$data/second" "$root/32/branches.bin"
first=$(digest "$data/first")
second=$(digest "$data/second")
jq -nc --arg a "$first" --arg b "$second" \
    '{uninterrupted: false, observations: [{segments: [0], steps: 3, branch_sha256: $a},
      {segments: [32], steps: 2, branch_sha256: $b}]}' >"$data/recorded"
call "$work/tmp/recording" recordings "$root" "$data/recorded"
fact "$(if cmp -s "$work/tmp/recording" "$data/whole"; then echo true; else echo false; fi)"
printf '\013\004\010' >"$root/32/branches.bin"
refusal call "$work/tmp/recording" recordings "$root" "$data/recorded"

mkdir "$data/observer"
probe_sites segmented "$data/observer"
echo '{}' >"$data/hashes"
for file in "$data/observer"/*; do
    pin=$(digest "$file")
    jq -cS --arg k "${file##*/}" --arg v "$pin" '.[$k] = $v' "$data/hashes" >"$work/next"
    mv "$work/next" "$data/hashes"
done
build=$here/regenerated_branches/fixtures/snapshot-build.json
jq -cS '{profile: "snapshot", model_sha256: "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa",
    runtime_sources: .snapshot, uninterrupted: false}' "$here/regenerated_branches/runtime.json" >"$data/report"
provenance() { call "$work/tmp/build" provenance "$root" "$data/report" "$data/hashes"; }
pretty "$build" "$root/build.json"
provenance
fact "$(jq -n --slurpfile a "$work/tmp/build" --slurpfile b "$build" '$a == $b')"
printf ' ' >>"$root/build.json"
refusal provenance
for key in $(get -r '.build[]'); do
    jq --arg k "$key" '.inputs[$k] = "0" * 64' "$build" >"$data/changed"
    pretty "$data/changed" "$root/build.json"
    refusal provenance
done
jq '.object_sha256 = "invalid"' "$build" >"$data/changed"
pretty "$data/changed" "$root/build.json"
refusal provenance

# Check the branch, control and register files of one short run.
head -c 816 /dev/zero >"$data/request"
head -c 784 /dev/zero >"$root/bank.bin"
cp "$work/recent" "$root/branches.bin"
records "$root/control.bin" controls 5
printf '[0]' >"$data/indices"
observed() { records "$work/tmp/observed" observed "$1" "$root" "$work/states" "$data/request" "$data/indices"; }
observed regenerated
fact "$(jq .final "$work/tmp/observed")"
refusal observed snapshot
i=0
while [ "$i" -lt "$(get '.hints | length')" ]; do
    cp "$work/recent" "$root/branches.bin"
    place=$(get ".hints[$i][0]")
    mask=$(get ".hints[$i][1]")
    flip "$root/branches.bin" "$place" "$mask"
    refusal observed regenerated
    i=$((i+1))
done
cp "$work/recent" "$root/branches.bin"
records "$root/control.bin" controls 4
refusal observed regenerated
records "$root/control.bin" controls 5
{ head -c 783 /dev/zero; printf x; } >"$root/bank.bin"
refusal observed regenerated

# Split a packet stream. The first packet has one tag and three values.
pins() {
    pin=$(digest "$1")
    jq -nc --arg h "$pin" --argjson n "$(size "$1")" --argjson s "$2" --argjson t "$3" \
        '{bytes: $n, sha256: $h, segments: $s, steps: $t}' >"$data/pins"
}
{ printf '\004\000\000\000\000\000\000\000'; head -c 4 "$data/code"; printf '\001\001\001\002'
    head -c 28 /dev/zero; } >"$data/head"
head -c 16 /dev/zero >"$data/tail"
cat "$data/head" "$data/tail" >"$data/stream"
pins "$data/stream" 2 2
printf '[1,1]' >"$data/counts"
records "$work/tmp/spans" spans "$data/pins" "$data/counts" "$data/stream"
complete=$(jq -c ". == [$(size "$data/head"),$(size "$data/tail")]" "$work/tmp/spans")
i=0
while [ "$i" -lt "$(get '.headers | length')" ]; do
    index=$(get ".headers[$i][0]")
    octets "$data/value" '.headers[$i][1:]' --argjson i "$i"
    { if [ "$index" -gt 0 ]; then head -c "$index" "$data/stream"; fi; cat "$data/value"
        if [ -s "$data/value" ]; then tail -c +$((index+2)) "$data/stream"; fi; } >"$data/changed"
    refusal records "$work/tmp/spans" spans "$data/pins" "$data/counts" "$data/changed"
    i=$((i+1))
done

# Double a packet of 36 bytes to a stream of 120,000 packets.
{ printf '\004\000\000\000\000\000\000\000\000\000\000\000\002\001\000\001'; head -c 20 /dev/zero; } >"$data/block"
unit=$(size "$data/block")
cp "$data/block" "$data/long"
while [ "$(size "$data/long")" -lt $((120000 * unit)) ]; do
    cat "$data/long" "$data/long" >"$data/double"
    mv "$data/double" "$data/long"
done
head -c $((120000 * unit)) "$data/long" >"$data/stream"
pins "$data/stream" 2 120000
printf '[116508,3492]' >"$data/counts"
records "$work/tmp/spans" spans "$data/pins" "$data/counts" "$data/stream"
fact "[$complete,$(jq -c ". == [$((116508 * unit)),$((3492 * unit))]" "$work/tmp/spans")]"

# Compare two one-packet segments with a continuous reference.
event() { printf "\\$1\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\000\\001\\001\\000\\001\\200"; head -c 18 /dev/zero; }
event 004 >"$data/first"
event 010 >"$data/last"
cat "$data/first" "$data/last" >"$data/pair"
pins "$data/pair" 2 2
printf '[1,1]' >"$data/counts"
printf '[0]' >"$data/zero"
printf '[1]' >"$data/one"
printf '[0,1]' >"$data/all"
printf '[1,0]' >"$data/reversed"
packets() { records "$1" packets "$data/pins" "$data/counts" "$root" "$root" "$2" "$3"; }
cp "$data/pair" "$root/run/instructions.bin"
cp "$data/pair" "$root/instructions.bin"
cp "$data/first" "$root/0/instructions.bin"
cp "$data/last" "$root/1/instructions.bin"
packets "$work/continuous" "$data/all" continuous
packets "$work/segments" "$data/all" segments
fact "$(jq -nc --slurpfile a "$work/continuous" --slurpfile b "$work/segments" '[$a == $b, $a[0][1].offset]')"
refusal packets "$work/tmp/packets" "$data/reversed" segments
i=0
while [ "$i" -lt "$(get '.events | length')" ]; do
    cp "$data/last" "$root/1/instructions.bin"
    place=$(get ".events[$i]")
    flip "$root/1/instructions.bin" "$place" 1
    refusal packets "$work/tmp/packets" "$data/one" segments
    i=$((i+1))
done
cat "$data/last" "$data/first" >"$root/instructions.bin"
refusal packets "$work/tmp/packets" "$data/all" continuous
cp "$data/first" "$root/instructions.bin"
refusal packets "$work/tmp/packets" "$data/all" continuous
cat "$data/first" "$data/first" >"$root/run/instructions.bin"
refusal packets "$work/tmp/packets" "$data/zero" segments

printf 'uint64_t read_mem(uint64_t address) { return 0; }' >"$data/source"
refusal instrument "$data/source"
printf data >"$data/original"
printf changed >"$data/changed"
ln -s "$data/original" "$data/symlink"
first=$(digest "$data/original")
last=$(digest "$data/changed")
refusal probe_pinned "$work/tmp/pinned" "$data/symlink" 20 "$first"
refusal probe_pinned "$work/tmp/pinned" "$data/original" 20 "$last"
call "$work/tmp/callers" cases callers
call "$work/tmp/last" cases tail
call "$work/tmp/every" cases segments
fact "$(jq -sc '[.[0], .[1][-2:], .[2]]' "$work/tmp/callers" "$work/tmp/last" "$work/tmp/every")"
refusal call "$work/tmp/reply" cases partial
jq -ncS --slurpfile a "$work/facts" --slurpfile b "$work/replies" '$a + $b' >"$work/observations"
if [ -n "${RUN_OBSERVATIONS:-}" ]; then cp "$work/observations" "$RUN_OBSERVATIONS"; fi
call "$work/verdict" controls "$work/observations"
cat "$work/verdict"
finished=yes
