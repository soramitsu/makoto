# shellcheck shell=sh disable=SC2016,SC2034
# The sets of runtime_replay.sh whose programs belong to the joint builds:
# the execution suites, the reset-to-MOPS trials, the scalar and vector
# floating-point trials and the retail image. runtime_replay.sh sources this
# file after its own functions, because it links with their joint_link_trial.
#
#   joint_set NAME     run one set and leave its rows in $work/set.json
#
# Requests, expected answers, drivers and comparisons come from the drivers
# that recorded the packets. effect_host.sh describes refusal_status, which
# separates a wrong answer of a program from a step that did not take place.
# Templates in quotes belong to jq and json_packets, and runtime_replay.sh
# reads the variables that this file only sets.

# shellcheck source=effect_host.sh
. "$here/effect_host.sh"
# shellcheck source=joint_suites.sh
. "$here/joint_suites.sh"
# shellcheck source=memory_trials.sh
. "$here/memory_trials.sh"
# shellcheck source=float_traces.sh
. "$here/float_traces.sh"
# shellcheck source=model_probe.sh
. "$here/model_probe.sh"
opt_inner=$evidence/qualification-inner-20261221

joint_set() {
    # float_models leaves the policy build in $stage and names both sources.
    mkdir "$stage"
    float_models 'changed policy source'
    staged
    case $1 in
        integrated/trials) suite_set combined trials ;;
        integrated/policy-trials) suite_set policy policy-trials ;;
        integrated/float-trials) scalar_set ;;
        integrated/memory) memory_set ;;
        integrated/retail) retail_set ;;
        closure/vector) fixed_set ;;
        concrete/vector) vector_set ;;
        *) proof_die "unknown set $1" ;;
    esac
}

# reproduce KIND DRIVER PIN NAME: a link with the original runtime has to be
# the recorded program. It is not run.
reproduce() {
    variant=original
    rm -rf "${work:?}/links"
    program=$(variant_link "$1" "$2" original)
    same "$(sha "$program")" "$3" || proof_die "recorded executable $4"
}

# settled FOLDER NAME...: the new files are the recorded ones. The digests
# are the result of the run. The shared trials have compared every answer of
# the programs before, so another file is no effect of a wrong body.
settled() {
    settled_folder=$1
    shift
    for name in "$@"; do
        (matched "$name" "$kept/$name" "$settled_folder/$name") || exit 1
        pin=$(sha "$settled_folder/$name") || exit 1
        jq -nc --arg k "$name" --arg v "$pin" '{($k):$v}'
    done >"$work/tmp/pins"
    jq -cs add "$work/tmp/pins" >"$work/result"
}

# counted_cases FILE: the counts of the run are those of the report.
counted_cases() {
    [ "$(jq --slurpfile new "$1" '.counts==$new[0]' "$work/report")" = true ] || proof_die 'case counts'
}

# steps_of FILTER: the facts of a set with one program per case.
steps_of() {
    facts '$report[0] as $r|{inputs:$r.files[$name]}+($r|'"$2"')' --arg name "$1" --slurpfile report "$work/report"
}

# suite_set KIND FOLDER: observe_suite below receives every suite.
suite_set() {
    build=$1
    pin=$(proof_value "$here/joint_trials/reports.json" "/$build")
    recorded "$joint/$2" "$pin"
    [ "$build" = policy ] || stage=$work/first
    model=$stage/armv9.c
    mkdir "$work/rows"
    trial_suites
    jq -acSs add "$work"/rows/*.json >"$work/set.json"
    [ "$(jq --slurpfile set "$work/set.json" '(.trials|keys)==($set[0]|keys)' "$work/report")" = true ] ||
        proof_die 'suite inventory'
}

# This replaces the step of joint_suites.sh that runs or replays a suite.
observe_suite() {
    driver_pin=$(sha "$suite/driver")
    input_pin=$(sha "$suite/inputs")
    output_pin=$(sha "$suite/expected")
    bytes=$(($(wc -c <"$suite/expected")))
    [ "$(jq --arg trial "$trial" --arg driver "$driver_pin" --arg input "$input_pin" --arg output "$output_pin" \
        --argjson bytes "$bytes" --slurpfile coverage "$suite/coverage" '.trials[$trial] as $row|
        $row=={driver:$driver,input:$input,output:$output,binary:$row.binary,coverage:$coverage[0],bytes:$bytes}' \
        "$work/report")" = true ] || proof_die "recorded suite $trial"
    pin=$(proof_value "$work/report" "/trials/$trial/binary")
    reproduce "$build" "$suite/driver" "$pin" "$trial"
    whole_kind=$build whole_name=$trial whole_driver=$suite/driver whole_input=$suite/inputs
    whole_output=$suite/expected
    facts '{inputs:$inputs,cases:([$coverage[0]|to_entries[]|select(.key!="changed")|.value]|add//0),
        coverage:$coverage[0]}' --arg inputs "$input_pin" --slurpfile coverage "$suite/coverage"
    variants "$trial" whole
    mv "$work/set.json" "$work/rows/$trial.json"
    echo "$trial" >>"$work/order"
    calls=$(jq -e .calls "$work/counted.json")
    shown=$(spoken "$work/broken.json")
    echo "$trial $calls $shown"
}

# spoken FILE prints the answer about a wrong body as the script did.
spoken() {
    if [ "$(jq .detected "$1")" = true ]; then found=True; else found=False; fi
    jq -rj .reason "$1" >"$work/tmp/words"
    words=$(runs bytes "$work/tmp/words" 4096)
    printf "{'detected': %s, 'reason': %s}\n" "$found" "${words#b}"
}

# The observer that the scalar and the vector sets share. Both models give
# the recorded source, and the original runtime the two recorded programs.
observer_set() {
    observer_source "$combined" "$work/driver.c"
    observer_source "$policy" "$work/other.c"
    same_file "$work/driver.c" "$work/other.c" && same_file "$work/driver.c" "$kept/driver.c" || proof_die observer
    for number in 0 1; do
        kind=combined
        [ "$number" = 0 ] || kind=policy
        pin=$(proof_value "$plan" "/links/$number")
        reproduce "$kind" "$work/driver.c" "$pin" observer
    done
}

# Both programs of a run. The collectors compare each of them.
observer_pair() {
    first_program=$(variant_link combined "$work/driver.c" first)
    second_program=$(variant_link policy "$work/driver.c" second)
}

# trace_index FILE POINTER writes traces.json next to the new programs.
trace_index() {
    rm -f "$data/traces.json"
    json "$work/tmp/index" "{\"traces\":\$1/$2}" "$1"
    spread "$work/tmp/index" "$data"
}

scalar_set() {
    pin=$(proof_value "$plan" /report)
    recorded "$joint/float-trials" "$pin" driver.c programs.bin answers.bin traces.json
    observer_set
    float_forms
    steps_of programs.bin '{cases:([.counts[].programs]|add),steps:([.counts[].steps]|add)}'
    variants 'both objects' scalar_run
}

scalar_run() {
    observer_pair
    collect_floats
    json "$work/tmp/cases" '$1/1' "$stage/head"
    counted_cases "$work/tmp/cases"
    trace_index "$stage/head" 3
    settled "$data" programs.bin answers.bin traces.json
}

vector_set() {
    pin=$(proof_value "$vectors" /report)
    recorded "$opt_concrete/vector" "$pin" driver.c hardware.bin programs.bin traces.json
    observer_set
    vector_selection
    cp "$kept/hardware.bin" "$data/hardware.bin"
    compare_host
    steps_of programs.bin '.total|{cases:.programs,steps:.instructions}'
    variants 'both objects' vector_run
}

vector_run() {
    observer_pair
    collect_vectors
    json "$work/tmp/cases" '$1/0/counts' "$stage/facts"
    counted_cases "$work/tmp/cases"
    trace_index "$stage/facts" 1
    settled "$data" programs.bin traces.json
}

fixed_set() {
    pin=$(proof_value "$fixed" /report)
    recorded "$closure/vector" "$pin" driver.c programs.bin traces.json
    observer_set
    fixed_parents
    fixed_references "$stage/callers" "$spans" "$combined"
    json "$stage/forms" '$1/0' "$stage/callers"
    steps_of programs.bin '.totals|{cases:.programs,steps:.steps}'
    variants 'both objects' fixed_run
}

fixed_run() {
    observer_pair
    collect_fixed
    json "$work/tmp/cases" '$1/0' "$stage/facts"
    counted_cases "$work/tmp/cases"
    trace_index "$stage/facts" 1
    settled "$data" programs.bin traces.json
}

memory_set() {
    pin=$(proof_value "$memory" /report)
    recorded "$joint/memory" "$pin" driver.c observer.c inputs.bin states.bin events.bin trials.json
    model=$combined
    memory_tables
    memory_source "$data/driver.c" "$model" driver.c.in
    memory_observer "$data/observer.c" "$stage/lib/rts.c"
    same_file "$data/driver.c" "$kept/driver.c" && same_file "$data/observer.c" "$kept/observer.c" ||
        proof_die 'memory observer'
    for kind in combined policy; do
        pin=$(proof_value "$memory" "/links/$kind/clean")
        reproduce "$kind" "$data/driver.c" "$pin" "$kind"
    done
    memory_requests
    json "$work/tmp/cases" '$1/counts' "$stage/report"
    counted_cases "$work/tmp/cases"
    steps_of inputs.bin '{cases:([.counts[].programs]|add),steps:([.counts[].instructions]|add)}'
    variants 'both objects' memory_run
}

# memory_link makes the clean and the monitored program of a build.
memory_run() {
    memory_link combined "$work/first"
    memory_link policy "$stage"
    memory_replies
    rm -rf "${work:?}/blobs"
    mkdir "$work/blobs"
    memory_blobs "$work/blobs"
    json "$work/tmp/index" '{"trials":$1}' "$stage/trials"
    spread "$work/tmp/index" "$work/blobs"
    settled "$work/blobs" inputs.bin states.bin events.bin trials.json
}

# The complete retail image, once for each build. retail_views issues the
# records without the derivation of the instruction schedule.
retail_set() {
    issued=$work/issued
    mkdir "$issued" "$work/rows"
    proof_call "$work/tmp/issued" retail_views issued "$opt_packet" "$here/retail_views/profiles.json"
    proof_call "$work/tmp/word" retail_views publish "$work/tmp/issued" "$issued"
    listed 'keys_unsorted[]' "$work/tmp/issued" >"$work/tmp/names"
    while read -r name; do
        take "$joint/retail/$name" "$kept/$name" 1048576
        same_file "$issued/$name" "$kept/$name" || proof_die "retail record $name"
    done <"$work/tmp/names"
    boot=$(proof_value "$issued/integrated-report.json" /boot_sha256)
    take "$joint/runner/request" "$work/boot" 53477376 "$boot"
    retail_build integrated "$work/first"
    retail_build constraint-policy "$stage"
    jq -acSs add "$work"/rows/*.json >"$work/set.json"
}

# retail_program FOLDER RUNTIME links the continuous observer as
# $place/sail-steps. Apart from sail.c every input has a recorded digest.
retail_program() {
    place=$work/program
    rm -rf "${place:?}"
    mkdir "$place"
    cp "$1"/lib/* "$place/"
    probe_instrument "$place"
    ln "$1/armv9.c" "$place/armv9.c"
    probe_adapter "$place" continuous
    rm "$place/armv9.c"
    cp "$1/armv9.o" "$place/"
    probe_digests "$place" "$work/tmp/sources"
    [ "$(jq --slurpfile new "$work/tmp/sources" '.inputs==$new[0]' "$issued/$retail-build.json")" = true ] ||
        proof_die 'recorded retail inputs'
    cp "$runtimes/$2.c" "$place/sail.c"
    probe_steps "$place" "$opt_gmp" continuous
}

# retail_build NAME FOLDER
retail_build() {
    retail=$1
    retail_program "$2" original
    same "$(sha "$place/sail-steps")" "$(proof_value "$issued/$retail-build.json" /exe)" ||
        proof_die 'recorded retail program'
    for body in broken candidate counted; do
        retail_program "$2" "$body"
        retail_run "$body"
        retail_streams "$body"
        case $body in
            broken) retail_wrong ;;
            candidate)
                retail_equal "$body"
                [ ! -e "$work/undecided" ] || retail_decide
                echo >>"$work/pins"
                pin=$(sha "$work/pins")
                jq -c --arg streams "$pin" '{streams:$streams,files:length}' "$work/pins" >"$work/first.json" ;;
            counted) retail_equal "$body"; mv "$work/counts" "$work/counted.json" ;;
        esac
        rm -rf "${work:?}/$body"
    done
    rm -rf "${work:?}/program"
    jq -nacS --arg name "$retail" --slurpfile result "$work/first.json" --slurpfile counts "$work/counted.json" \
        --slurpfile broken "$work/broken.json" --slurpfile report "$issued/$retail-report.json" \
        '{($name):{result:$result[0],update_fbits:$counts[0],broken:$broken[0],inputs:$report[0].boot_sha256,cases:1,
            steps:$report[0].steps}}' >"$work/rows/$retail.json"
    echo "$retail" >>"$work/order"
}

# retail_run BODY runs the image in $work/BODY. The two limits hold for the
# wrong body only: the bytes of each file and the processor time. The status
# is in `code`, a signal as a negative number.
retail_bytes=268435456
retail_seconds=600
retail_run() {
    folder=$work/$1
    mkdir "$folder"
    i=0
    while [ "$i" -lt 33 ]; do mkdir "$folder/$i"; i=$((i+1)); done
    : >"$folder/control.bin"
    : >"$folder/steps.log"
    head -c 4096 /dev/zero >"$work/page"
    # Shells count file sizes in units of 512 or 1,024 bytes.
    (ulimit -f 1; head -c 2048 /dev/zero >"$work/tmp/unit") 2>/dev/null || :
    blocks=$((retail_bytes/$(wc -c <"$work/tmp/unit")))
    code=0
    {
        (
            # With errexit, macOS sh gives a missing program status 1.
            set +e
            export RUNTIME_REPLAY_COUNTS="$work/page"
            cd "$folder" || exit 126
            if [ "$1" = broken ]; then ulimit -f "$blocks" && ulimit -t "$retail_seconds" || exit 126; fi
            exec "$place/sail-steps"
        ) <"$work/boot" >"$folder/control.bin" 2>"$folder/steps.log"
    } 2>/dev/null || code=$?
    case $code in 126|127) proof_die "sail-steps did not start $(head -c 300 "$folder/steps.log")" ;; esac
    [ "$code" -le 128 ] || code=$((128-code))
    room "$1"
    runs counts "$work/page" >"$work/counts"
}

# retail_streams BODY compares the digest of every recorded stream. It sets
# `problem` and `differing`. A missing file counts as an empty one.
retail_streams() {
    runs streams "$issued/streams.json" "$work/$1" >"$work/pins"
    jq -c --slurpfile new "$work/pins" '[to_entries[]|select($new[0][.key]!=.value)|.key]' "$issued/streams.json" \
        >"$work/different"
    differing=$(jq length "$work/different")
    problem="exit status $code"
    # The shell limits the processor time with this signal.
    [ "$code" != -24 ] || problem='time limit'
    shown=None
    [ "$code" = 0 ] || shown=$problem
    calls=$(jq -e .calls "$work/counts")
    echo "$retail $1 $shown $differing different streams $calls"
}

# A normal end with another status or stream shows the wrong body. After a
# signal the streams are cut off. retail_decide compares their common parts
# with the streams of the candidate, which are the recorded ones.
retail_wrong() {
    total=$(jq length "$issued/streams.json")
    detected=false
    [ "$code" = 0 ] && [ "$differing" = 0 ] || detected=true
    jq -nc --arg reason "$problem, $differing of $total streams differ" --argjson detected "$detected" \
        '{detected:$detected,reason:$reason}' >"$work/broken.json"
    rm -rf "${work:?}/undecided"
    [ "$code" -ge 0 ] || mv "$work/broken" "$work/undecided"
}

retail_decide() {
    listed 'keys[]' "$issued/streams.json" >"$work/tmp/names"
    decided=
    while read -r name; do
        [ -f "$work/undecided/$name" ] || continue
        answer=0
        word=$(LC_ALL=C cmp "$work/undecided/$name" "$work/candidate/$name" 2>/dev/null) || answer=$?
        [ "$answer" -le 1 ] || proof_die "cannot compare $name"
        # cmp names a place only if a common byte differs.
        case $word in *' differ: '*) decided=$name; break ;; esac
    done <"$work/tmp/names"
    rm -rf "${work:?}/undecided"
    [ -n "$decided" ] || proof_die "the broken body was not tested, $(jq -r .reason "$work/broken.json")"
}

# retail_equal BODY: a clean end, the recorded streams and no other file.
retail_equal() {
    if [ "$code" != 0 ] || [ "$differing" != 0 ]; then
        some=$(jq -r '"["+(.[:4]|map("\u0027"+.+"\u0027")|join(", "))+"]"' "$work/different")
        proof_die "retail $1 $shown $some"
    fi
    (cd "$work/$1" && find . -type f) >"$work/tmp/present"
    [ "$(jq -nR --slurpfile streams "$issued/streams.json" '([inputs|.[2:]]|sort)==($streams[0]|keys)' \
        "$work/tmp/present")" = true ] || proof_die 'retail stream inventory'
}
