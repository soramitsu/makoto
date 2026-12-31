#!/bin/sh
# Repeat recorded native executions with the repaired update_fbits and
# count its calls.
#
# Every program, input and expected output comes from the recorded packet.
# Only sail.c in the link changes. Each set runs on the candidate, on a copy
# that counts the calls and on a wrong body that has to be noticed.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
sets='integrated/trials integrated/policy-trials integrated/float-trials integrated/memory integrated/retail
closure/execution closure/storage closure/vector closure/atomic concrete/replay concrete/supplement concrete/scalar
concrete/vector'
usage() {
    echo 'usage: runtime_replay.sh --evidence DIR --gmp DIR --out DIR --set NAME [--set NAME]... [--temp DIR]'
    printf 'sets: %s\n' "$sets"
}
# The links are large. --temp holds all temporary files. Without a template
# mktemp of macOS ignores TMPDIR.
previous=
temporary=
for word in "$@"; do
    [ "$previous" != --temp ] || temporary=$word
    case $word in --temp=*) temporary=${word#*=} ;; esac
    previous=$word
done
if [ -n "$temporary" ]; then
    export TMPDIR="$temporary"
    mktemp() {
        if [ "$*" = -d ]; then command mktemp -d "${temporary%/}/replay.XXXXXXXXXX"; else command mktemp "$@"; fi
    }
fi
# shellcheck source=closure_host.sh
. "$here/closure_host.sh"
names=
count=$#
while [ "$count" -gt 0 ]; do
    name=
    case $1 in
        --help|-h) usage; finished=yes; exit 0 ;;
        --set) [ "$count" -gt 1 ] || misuse 'argument --set: expected one argument'
            name=$2; shift; count=$((count-1)) ;;
        --set=*) name=${1#*=} ;;
        *) set -- "$@" "$1" ;;
    esac
    shift
    count=$((count-1))
    [ -n "$name" ] || continue
    case " $(printf %s "$sets" | tr '\n' ' ') " in *" $name "*) ;; *) misuse "argument --set: invalid choice: '$name'" ;; esac
    names="$names $name"
done
# The Python script compared the plans of the joint sets for every set.
replay_plans() {
    (
        # shellcheck source=memory_trials.sh
        . "$here/memory_trials.sh"
        # shellcheck source=float_traces.sh
        . "$here/float_traces.sh"
        memory_plans
        float_plans
    ) || exit 1
}
# shellcheck disable=SC2034
host_plans=replay_plans
opt_evidence='' opt_gmp='' opt_out='' opt_temp='' opt_archive=''
host_options 'evidence gmp out temp set' '' 'evidence gmp out set' "$@" ${names:+"--set=$names"}
evidence=$(CDPATH='' cd -- "$opt_evidence" && pwd -P)
opt_gmp=$(CDPATH='' cd -- "$opt_gmp" && pwd -P)
mkdir -p -- "$opt_out"
opt_out=$(CDPATH='' cd -- "$opt_out" && pwd -P)
opt_packet=$evidence/qualification-sail-20261221
opt_arm=$evidence/qualification-dispatch-20261221/arm64
opt_effects=$evidence/qualification-effects-20261221
opt_concrete=$evidence/qualification-concrete-20261222
opt_build=$evidence/armv9-policy-20261222
closure=$evidence/qualification-closure-20261222
joint=$evidence/qualification-integrated-20261222
runtimes=$work/runtimes
kept=$work/kept
runtime_plans=$here/runtime_sources
scalar=$(proof_value "$here/scalar_selection/profile.json" /report)

runs() { answer runtime_runs "$@"; }

# A wrong body is detected only if the check itself saw a wrong result: a
# difference from the record, a program that ends with an error status or a
# refused link. These have status 99, which no tool here uses. Every other
# failure stops the driver, also in the run of a wrong body.
noticed() {
    printf '%s\n' "$1" >&2
    exit 99
}

# A signal is no answer about the runtime. The time limit ends with one.
ended() {
    [ "$code" -ge 0 ] || proof_die "$1"
    noticed "$1"
}

# matched LABEL RECORDED OBSERVED: the reader answers `same` or names the
# first different byte.
matched() {
    proof_reader runtime_runs
    answer=0
    "$reader" same "$1" "$2" "$3" >"$work/tmp/word" 2>"$work/tmp/note" || answer=$?
    [ "$answer" != 0 ] || [ "$(cat "$work/tmp/word")" != same ] || return 0
    note=$(cat "$work/tmp/note")
    case $answer$note in "1$1 differs from the record at byte "*) noticed "$note" ;; esac
    proof_die "$1 was not compared, status $answer $note"
}

library() { for file in "$1"/lib/*; do pin=$(sha "$file"); echo "$pin ${file##*/}"; done; }

# laboratory SET: both pinned builds and the runtimes of the set. For a joint
# set the combined build stays in $work/first.
laboratory() {
    mkdir "$work/first" "$runtimes" "$kept"
    joint_stage combined "$opt_packet" "$opt_arm" "$work/first"
    joint_verify combined "$evidence/armv9-integrated-20261222" "$work/first"
    cp "$work/first/lib/sail.c" "$runtimes/original.c"
    library "$work/first" >"$work/library"
    # The joint sets link this build too.
    case $1 in integrated/*|*/vector) ;; *) rm -r "${work:?}/first" ;; esac
    proof_reader runtime_sources
    "$reader" apply "$runtime_plans/repair.json" repair "$runtimes/original.c" >"$runtimes/candidate.c" 2>/dev/null ||
        proof_die 'single bit primitive changed'
    same "$(sha "$runtimes/candidate.c")" "$(proof_value "$runtime_plans/repair.json" /pins/sail.c)" ||
        proof_die 'different candidate'
    for name in counted broken inverted; do
        proof_call "$runtimes/$name.c" runtime_sources apply "$runtime_plans/replay.json" "$name" \
            "$runtimes/candidate.c"
    done
}

# Each link of a recorded driver takes sail.c from the current runtime. The
# caller has compared the recorded one.
variant=
joint_link_trial() {
    # A command substitution runs this, so each step returns its failure.
    folder=$(CDPATH='' cd -- "$1" && pwd -P) || return 1
    output=$3
    gmp=$2
    shift 3
    cp "$runtimes/$variant.c" "$folder/sail.c" || return 1
    sources=$(jq -r '.sources|join(" ")' "$here/joint_build/profile.json") || return 1
    code=0
    # The source names contain no spaces.
    # shellcheck disable=SC2086
    (cd "$folder" && /usr/bin/clang -Wl,-reproducible -O0 -DHAVE_SETCONFIG -I "$gmp/include" "$@" \
        trial.c $sources armv9.o -L "$gmp/lib" -lgmp -lz -o "$output") >"$work/tmp/link" 2>&1 || code=$?
    [ "$code" = 0 ] || refused_link 'trial link failed'
    echo "$folder/$output"
}

# Clang refuses a wrong body with a place in a source or the name of a symbol.
# A missing compiler, file or disk space is an error of the run.
refused_link() {
    case $variant in broken|inverted)
        if [ "$code" = 1 ] && ! grep -Eq 'fatal error|No space left' "$work/tmp/link" &&
            grep -Eq '^[^ :]+\.[ch]:[0-9]+:[0-9]+: error: |^Undefined symbols for |^duplicate symbol ' "$work/tmp/link"
        then
            noticed "exit status $code"
        fi ;;
    esac
    proof_die "$1 $(tail -c 500 "$work/tmp/link")"
}

# variant_link KIND DRIVER NAME links a driver with one build and the current
# runtime and prints the path of the program.
variant_link() {
    linked_build=$work/first
    [ "$1" = combined ] || linked_build=$stage
    mkdir -p "$work/links" && mkdir "$work/links/$3" || return 1
    joint_link "$1" "$opt_gmp" "$2" "$linked_build" "$work/links/$3"
}

# recorded FOLDER PIN NAME...: files of a pinned report, in $kept.
recorded() {
    from=$1
    take "$1/report.json" "$work/report" 1048576 "$2"
    shift 2
    for name in "$@"; do
        pin=$(proof_value "$work/report" "/files/$name")
        take "$from/$name" "$kept/$name" 67108864 "$pin"
    done
}

# launch FOLDER PROGRAM INPUT [ARGUMENT] runs a program. Its status is in
# `code`, with a signal as a negative number.
launch() {
    place=$1
    program=$2
    input=$3
    shift 3
    concrete_launch "$place" "$program" "$input" "$work/tmp/stdout" "$@"
}

quiet() { [ "$code" = 0 ] && [ ! -s "$work/tmp/stderr" ] && [ ! -s "$work/tmp/stdout" ]; }

# attempt VARIANT RUN: the status is in `status`, the reason of a failure in
# $work/failure and the counters in $work/counts.
attempt() {
    variant=$1
    head -c 4096 /dev/zero >"$work/page"
    rm -rf "${work:?}/links" "${work:?}/result"
    # errexit has to hold within the run.
    set +e
    (
        set -e
        # The shared trials end a wrong result with this status.
        refusal_status=99
        export RUNTIME_REPLAY_COUNTS="$work/page"
        "$2"
    ) 2>"$work/failure"
    status=$?
    set -e
    runs counts "$work/page" >"$work/counts" || exit 1
}

room() {
    head -c 1048576 /dev/zero >"$work/tmp/room" || proof_die "no space to test the $1 body"
    rm "$work/tmp/room"
}

# wrong BODY RUN leaves its answer in $work/wrong.json. RUN may print.
wrong() {
    attempt "$1" "$2"
    case $status in
        0) echo '{"detected":false,"reason":""}' >"$work/wrong.json" ;;
        99)
            # The programs write files of their own. On a full disk these
            # would differ as well.
            room "$1"
            jq -nc --rawfile reason "$work/failure" '{detected:true,reason:($reason|sub("\n$";"")|.[:240])}' \
                >"$work/wrong.json" ;;
        *) proof_die "the $1 body was not tested, status $status $(cat "$work/failure")" ;;
    esac
}

# variants LABEL RUN: the row of one set with the facts in $work/facts.
variants() {
    attempt candidate "$2"
    [ "$status" = 0 ] || proof_die "$(cat "$work/failure")"
    [ "$(jq add "$work/counts")" = 0 ] || proof_die 'uncounted build wrote counts'
    mv "$work/result" "$work/first.json"
    attempt counted "$2"
    [ "$status" = 0 ] || proof_die "$(cat "$work/failure")"
    cmp -s "$work/result" "$work/first.json" || proof_die 'counting changed the result'
    mv "$work/counts" "$work/counted.json"
    [ "$(jq .processes "$work/counted.json")" -gt 0 ] || proof_die 'counting build did not start'
    wrong broken "$2"
    mv "$work/wrong.json" "$work/broken.json"
    printf '{}\n' >"$work/inverted.json"
    # On zero words the first wrong body is right when the bit is zero.
    calls=$(jq -e .calls "$work/counted.json")
    detected=$(jq .detected "$work/broken.json")
    if [ "$calls" != 0 ] && [ "$detected" != true ]; then
        wrong inverted "$2"
        jq -c '{inverted:.}' "$work/wrong.json" >"$work/inverted.json"
    fi
    jq -nacS --arg label "$1" --slurpfile result "$work/first.json" --slurpfile counts "$work/counted.json" \
        --slurpfile broken "$work/broken.json" --slurpfile inverted "$work/inverted.json" --slurpfile facts "$work/facts" \
        '{($label):({result:$result[0],update_fbits:$counts[0],broken:$broken[0]}+$inverted[0]+$facts[0])}' \
        >"$work/set.json"
}

# facts JQ [ARGUMENT]...
facts() { filter=$1; shift; jq -nc "$@" "$filter" >"$work/facts"; }

# One process, one input stream and one complete output stream. In this and
# the following runs a plain assignment keeps the status of a refusal.
whole_kind=policy
whole() {
    program=$(variant_link "$whole_kind" "$whole_driver" "$whole_name")
    launch "${program%/*}" "$program" "$whole_input"
    if [ "$code" != 0 ] || [ -s "$work/tmp/stderr" ]; then
        size=$(($(wc -c <"$work/tmp/stdout")))
        start=$(runs bytes "$work/tmp/stderr" 120)
        ended "$whole_name exit status $code after $size bytes $start"
    fi
    matched "$whole_name" "$whole_output" "$work/tmp/stdout"
    output=$(sha "$work/tmp/stdout")
    jq -nc --arg output "$output" --argjson bytes "$(($(wc -c <"$work/tmp/stdout")))" \
        '{bytes:$bytes,output:$output}' >"$work/result"
}

# Direct calls with the complete register bank and byte traffic.
sequence() {
    compiled
    native=$(cat "$work/native")
    pin=$(proof_value "$work/report" /native)
    [ "$native" = "$pin" ] || noticed 'register bank differs from the pinned digest'
    matched 'byte traffic' "$kept/native.txt" "$data/native.txt"
    size=$(($(wc -c <"$work/plain")))
    reduced
    matched 'initial bank' "$kept/seeds.txt" "$data/seeds.txt"
    matched 'register changes' "$kept/bank.txt" "$data/bank.txt"
    seen=$(sha "$data/native.txt")
    jq -nc --arg bank "$native" --argjson bytes "$size" --arg traffic "$seen" \
        '{bank:$bank,bytes:$bytes,traffic:$traffic}' >"$work/result"
}

sequences() {
    inputs=$(sha "$work/inputs")
    same "$(sha "$work/driver.c")" "$(proof_value "$work/report" /driver)" &&
        same "$inputs" "$(proof_value "$work/report" /inputs)" ||
        proof_die 'recorded sequence inputs'
    # shellcheck disable=SC2016
    facts '{inputs:$inputs,cases:$cases}' --arg inputs "$inputs" \
        --argjson cases "$(jq '.[0]|length' "$work/requests.json")"
    variants 'policy object' sequence
}

direct() {
    program=$(concrete_link "$opt_gmp" "$1" direct)
    launch "${program%/*}" "$program" "$2" plain
    quiet || ended "direct exit status $code"
    take "${program%/*}/plain" "$work/tmp/bank" 67108864
    matched 'direct bank' "$3" "$work/tmp/bank"
}

# traffic DRIVER REQUESTS PLAIN TARGETS OUT captures the memory of rts.c.
traffic() {
    folder=$work/links/traffic
    mkdir -p "$folder"
    cp "$stage"/lib/* "$stage/armv9.o" "$folder/"
    concrete_observer "$folder/rts.c"
    cp "$1" "$folder/trial.c"
    program=$(joint_link_trial "$folder" "$opt_gmp" trial)
    launch "$folder" "$program" "$2" memory.log
    [ "$code" = 0 ] || ended "exit status $code"
    [ ! -s "$work/tmp/stderr" ] || noticed 'traffic diagnostics'
    take "$folder/memory.log" "$work/tmp/bank" 67108864
    matched 'observed bank' "$3" "$work/tmp/bank"
    printf %s "$4" >"$work/tmp/targets"
    # The reader has one text for every refusal. The files are in place, so
    # it refuses the observed traffic.
    for name in "$2" "$3" "$work/tmp/stdout"; do [ -r "$name" ] || proof_die "bad input ${name##*/}"; done
    proof_reader ram_trials
    answer=0
    "$reader" gather "$2" "$3" "$work/tmp/stdout" "$work/tmp/targets" >"$5" 2>"$work/tmp/note" || answer=$?
    note=$(cat "$work/tmp/note")
    [ "$answer$note" != '1invalid memory trace or control' ] || noticed "$note"
    [ "$answer" = 0 ] && [ -s "$5" ] || proof_die "byte traffic was not read, status $answer $note"
}

# The recorder includes the complete model. Its object does not depend on
# sail.c.
recorder() {
    folder=$work/recorder
    mkdir "$folder"
    cp "$stage"/lib/*.h "$folder/"
    cat "$stage/armv9.c" "$work/probes.c" >"$folder/merged.c"
    (cd "$folder" && /usr/bin/clang -I "$opt_gmp/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c merged.c) ||
        proof_die 'recorder compilation failed'
}

replayed_run() {
    direct "$work/direct.c" "$data/cases.bin" "$kept/direct.log"
    folder=$work/links/direct
    cp "$work/recorder/merged.o" "$folder/"
    sources=$(jq -r '.sources|join(" ")' "$here/joint_build/profile.json")
    code=0
    # The source names contain no spaces.
    # shellcheck disable=SC2086
    (cd "$folder" && /usr/bin/clang -I "$opt_gmp/include" -DHAVE_SETCONFIG -O0 -Wl,-reproducible $sources merged.o \
        -L "$opt_gmp/lib" -lgmp -lz -o recorder) >"$work/tmp/link" 2>&1 || code=$?
    [ "$code" = 0 ] || refused_link 'recorder link failed'
    launch "$folder" ./recorder "$data/cases.bin" pairs
    quiet || ended 'recorder diagnostics'
    take "$folder/pairs" "$work/tmp/pairs" 67108864
    matched 'helper observations' "$kept/paired.log" "$work/tmp/pairs"
    program=$(concrete_link "$opt_gmp" "$work/seed.c" seeds)
    launch "${program%/*}" "$program" /dev/null
    [ "$code" = 0 ] || ended "exit status $code"
    [ ! -s "$work/tmp/stderr" ] || noticed "unexpected diagnostic $(head -c 300 "$work/tmp/stderr")"
    matched 'initial banks' "$kept/seeds.txt" "$work/tmp/stdout"
    traffic "$work/direct.c" "$data/cases.bin" "$kept/direct.log" 2090 "$work/tmp/traffic"
    matched 'byte traffic' "$kept/c-memory.txt" "$work/tmp/traffic"
    cp "$work/pins.json" "$work/result"
}

supplement_run() {
    direct "$work/driver.c" "$data/cases.bin" "$kept/direct.log"
    traffic "$work/driver.c" "$data/cases.bin" "$kept/direct.log" 483 "$work/tmp/traffic"
    matched 'byte traffic' "$kept/c-memory.txt" "$work/tmp/traffic"
    cp "$work/pins.json" "$work/result"
}

# kept_pins NAME...: the digests of recorded files as an object.
kept_pins() {
    for name in "$@"; do
        pin=$(sha "$kept/$name")
        jq -nc --arg k "$name" --arg v "$pin" '{($k):$v}'
    done >"$work/tmp/pins"
    jq -cs add "$work/tmp/pins" >"$work/pins.json"
}

# The policy model with the runtime of the first build.
staged() {
    library "$stage" >"$work/tmp/library"
    cmp -s "$work/library" "$work/tmp/library" || proof_die 'two recorded runtimes'
    joint_verify policy "$opt_build" "$stage"
}

closure_set() {
    case $1 in
    execution)
        recorded "$closure/execution" "$execution" seeds.txt native.txt bank.txt
        generate
        prepare
        wired
        staged
        sequences ;;
    atomic)
        recorded "$closure/execution" "$execution" seeds.txt
        recorded "$closure/atomic" "$atomic" native.txt bank.txt
        atomic_inputs
        staged
        sequences ;;
    storage)
        pin=$(proof_value "$here/storage_trials/proof.json" /report)
        recorded "$closure/storage" "$pin" probe.bin
        concrete_model "$opt_packet" "$opt_arm"
        staged
        proof_call "$work/tmp/samples" storage_trials probe
        head -c "$((6240*24))" "$work/tmp/samples" >"$work/samples"
        whole_driver=$here/closure_storage.c
        inputs=$(sha "$work/samples")
        same "$(sha "$whole_driver")" "$(proof_value "$work/report" /driver)" &&
            same "$inputs" "$(proof_value "$work/report" /inputs)" || proof_die 'storage probe'
        whole_name=storage whole_input=$work/samples whole_output=$kept/probe.bin
        # shellcheck disable=SC2016
        facts '{inputs:$inputs,cases:6240}' --arg inputs "$inputs"
        variants 'RAM and tag probe' whole ;;
    esac
}

concrete_set() {
    case $1 in
    replay)
        recorded "$opt_concrete/replay" "$closure_replayed" cases.bin helpers.txt direct.log paired.log seeds.txt \
            c-memory.txt
        take "$joint/targets.csv" "$work/tmp/targets.csv" 2097152 "$concrete_prior"
        proof_call "$work/keys.json" concrete_events select "$work/tmp/targets.csv"
        concrete_replayed "$opt_packet" "$opt_arm" "$opt_effects"
        same "$(sha "$work/direct.c")" "$(proof_value "$work/report" /direct)" &&
            same "$(sha "$work/probes.c")" "$(proof_value "$work/report" /instrumentation)" &&
            cmp -s "$data/cases.bin" "$kept/cases.bin" && cmp -s "$data/helpers.txt" "$kept/helpers.txt" ||
            proof_die 'replay inputs'
        same "$(sha "$work/seed.c")" "$(proof_value "$work/report" /seed_driver)" || proof_die 'seed driver'
        staged
        kept_pins direct.log paired.log seeds.txt c-memory.txt
        recorder
        inputs=$(sha "$data/cases.bin")
        # shellcheck disable=SC2016
        facts '{inputs:$inputs,cases:$report[0].original_executions,distinct:$report[0].cases}' \
            --arg inputs "$inputs" --slurpfile report "$work/report"
        variants 'policy object' replayed_run ;;
    supplement)
        recorded "$opt_concrete/supplement" "$closure_supplement" cases.bin direct.log c-memory.txt
        proof_call "$work/tmp/keys" concrete_runs inputs "$work" "$joint" "$opt_effects" "$opt_concrete/replay"
        concrete_supplemented "$opt_packet" "$opt_arm"
        same "$(sha "$work/driver.c")" "$(proof_value "$work/report" /driver)" &&
            cmp -s "$data/cases.bin" "$kept/cases.bin" || proof_die 'supplement inputs'
        staged
        kept_pins direct.log c-memory.txt
        calls=$(awk 'END { print NR }' "$kept/direct.log")
        inputs=$(sha "$data/cases.bin")
        # shellcheck disable=SC2016
        facts '{inputs:$inputs,cases:$cases,distinct:($cases/2|floor)}' --arg inputs "$inputs" \
            --argjson cases "$calls"
        variants 'policy object' supplement_run ;;
    scalar)
        recorded "$opt_concrete/scalar" "$scalar" driver.c inputs.bin outputs.bin
        concrete_model "$opt_packet" "$opt_arm"
        staged
        whole_name=scalar whole_driver=$kept/driver.c whole_input=$kept/inputs.bin whole_output=$kept/outputs.bin
        inputs=$(sha "$kept/inputs.bin")
        # shellcheck disable=SC2016
        facts '{inputs:$inputs,cases:$report[0].states}' --arg inputs "$inputs" \
            --slurpfile report "$work/report"
        variants 'policy object' whole ;;
    esac
}

# shellcheck disable=SC2086
set -- $names
if [ "$#" -gt 1 ]; then
    for name in "$@"; do
        sh "$0" --evidence "$evidence" --gmp "$opt_gmp" --out "$opt_out" ${opt_temp:+--temp "$opt_temp"} --set "$name"
    done
    finished=yes
    exit 0
fi
published=$(printf %s "$1" | tr / -).json
[ ! -e "$opt_out/$published" ] || proof_die "existing result $published"
laboratory "$1"
case $1 in
    closure/execution|closure/atomic|closure/storage) closure_set "${1#*/}" ;;
    concrete/replay|concrete/supplement|concrete/scalar) concrete_set "${1#*/}" ;;
    *)
        # shellcheck source=runtime_joint.sh
        . "$here/runtime_joint.sh"
        joint_set "$1" ;;
esac
measured=$(sha "$work/set.json")
# The file is sorted. The printed rows keep the order of the runs.
[ -e "$work/order" ] || listed 'keys_unsorted[]' "$work/set.json" >"$work/order"
rows=$(jq -r --rawfile order "$work/order" '["calls","clears a set bit","bodies differ","nonzero operand",
    "nonzero position","bit above one","position above 63","processes"] as $slots|
    ($order|split("\n")[:-1]) as $names|if ($names|sort)!=keys then error("printed rows") else . end|
    "{"+([$names[] as $name|"\($name|tojson): {"+(.[$name].update_fbits as $c|
    [$slots[]|"\(tojson): \($c[.])"]|join(", "))+"}"]|join(", "))+"}"' "$work/set.json")
[ -n "$rows" ] || proof_die 'missing rows'
cp "$work/set.json" "$opt_out/$published"
printf '%s %s %s\n' "$1" "$measured" "$rows"
finished=yes
