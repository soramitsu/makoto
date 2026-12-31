#!/bin/sh
# Compare the full register bank and the ordered byte memory after direct
# Sail and C sequences.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: closure_execution.sh --packet DIR --arm DIR --effects DIR --concrete DIR'
    echo '       (--archive DIR | --out DIR --build DIR --gmp DIR --switch DIR --z3 FILE [--memo FILE])'
    echo '       closure_execution.sh --run-atomic --packet DIR --arm DIR --effects DIR --execution DIR'
    echo '       (--archive DIR | --out DIR --build DIR --gmp DIR --switch DIR --z3 FILE [--memo FILE])'
    echo '       closure_execution.sh --run-storage --packet DIR --arm DIR --execution DIR'
    echo '       (--archive DIR | --out DIR --build DIR --gmp DIR --lean-bin DIR)'
    echo '       closure_execution.sh --run-atomic-proof --packet DIR --arm DIR'
    echo '       (--archive DIR | --out DIR --lean-bin DIR)'
}
case ${1:-} in --help|-h) usage; exit 0 ;; esac
# shellcheck source=closure_host.sh
. "$here/closure_host.sh"

mode=
for word in "$@"; do
    case $word in
    --help|-h) usage; finished=yes; exit 0 ;;
    --run-atomic|--run-storage|--run-atomic-proof)
        [ "${mode:-$word}" = "$word" ] || misuse "argument $word: not allowed with argument $mode"
        mode=$word ;;
    esac
done
opt_packet='' opt_arm='' opt_effects='' opt_concrete='' opt_execution='' opt_lean_bin=''
opt_build='' opt_gmp='' opt_switch='' opt_z3='' opt_memo=''
case $mode in
--run-storage)
    host_options 'packet arm build gmp execution lean-bin out archive' run-storage 'packet arm execution' "$@" ;;
--run-atomic-proof) host_options 'packet arm lean-bin out archive' run-atomic-proof 'packet arm' "$@" ;;
--run-atomic)
    host_options 'packet arm effects execution build gmp switch z3 memo out archive' run-atomic \
        'packet arm effects execution' "$@" ;;
*)
    host_options 'packet arm effects concrete build gmp switch z3 memo out archive' '' \
        'packet arm effects concrete' "$@" ;;
esac

# counts FILE: an object of numbers as Python prints it.
counts() { jq -r '"{\([to_entries[]|"'\''\(.key)'\'': \(.value)"]|join(", "))}"' "$1"; }

# interpreted BANK: the Sail result of each sequence.
interpreted() {
    echo 'Native links agree. Running Sail.'
    mkdir "$work/sail"
    concrete_stage "$opt_packet" "$opt_switch" "$opt_z3" "$work/sail"
    root=$work/sail/arm-v9.4-a
    cp "$work/plugin.ml" "$root/compare.ml"
    cp "$1" "$root/bank"
    cp "$data/seeds.txt" "$root/"
    cp "$work/image.txt" "$root/image"
    concrete_compare "$work/sail" "$opt_memo" compare.ml
    take "$root/independent" "$data/verdicts.txt" 8388608
    take "$root/traffic" "$data/sail.txt" 8388608
}

controls() {
    proof_call "$work/tmp/controls" closure_trials controls "$data/seeds.txt" "$data/bank.txt"
    proof_split "$work/tmp/controls" "$work/reasons.json" "$work/controls"
}

# recorded LIMIT PIN NAME...: the observations of the archive.
recorded() {
    limit=$1
    take "$opt_archive/report.json" "$work/manifest" 1048576 "$2"
    shift 2
    proof_value "$work/manifest" /native >"$work/native"
    for name in "$@"; do
        pin=$(proof_value "$work/manifest" "/files/$name")
        take "$opt_archive/$name" "$data/$name" "$limit" "$pin"
    done
}

# expanded REFUSAL: rebuild the complete output from the changes.
expanded() {
    proof_call "$work/expanded" closure_trials expand "$work/pair.json" "$work/modes.json" "$work/keys.json" \
        "$data/seeds.txt" "$data/bank.txt"
    same "$(proof_value "$work/expanded" /0)" "$(cat "$work/native")" || proof_die "$1"
    json "$work/ordered.json" "\$1/1" "$work/expanded"
}

# traffic MODE: check the recorded C memory and write it for Sail.
traffic() {
    json "$work/tmp/regions" "[\$1/1,\$1/2]" "$work/requests.json"
    proof_call "$work/tmp/memory" closure_trials "$1" "$work/tmp/regions" "$data/native.txt"
    proof_split "$work/tmp/memory" "$work/ram.json" "$work/events"
    proof_call "$work/memory.txt" ram_trials serialize "$work/events"
}

published() {
    measured=$(proof_archive seal compact "$data" "$work/report") || exit 1
    echo "$1 $measured"
    [ "$measured" = "$2" ] || proof_die 'different comparison report'
    deliver "$2"
}

execute() {
    generate
    prepare
    wired
    sail_inputs
    if [ -n "$opt_out" ]; then
        [ -n "$opt_build" ] && [ -n "$opt_gmp" ] && [ -n "$opt_switch" ] && [ -n "$opt_z3" ] ||
            proof_die 'supply --build --gmp --switch and --z3'
        compiled
        reduced
        controls
        interpreted "$work/controls"
    else
        recorded 33554432 "$execution" seeds.txt bank.txt native.txt verdicts.txt sail.txt
        controls
    fi
    expanded 'incomplete state recovery'
    proof_call "$work/totals" closure_trials verdicts "$work/ordered.json" "$data/verdicts.txt"
    traffic memory
    ordered=$(proof_archive count "$work/ordered.json")
    refused=$(proof_archive count "$work/reasons.json")
    # The last lines answer the changed requests.
    [ "$(awk 'END { print NR }' "$data/sail.txt")" = "$((ordered+refused))" ] &&
        head -n "$ordered" "$data/sail.txt" | cmp -s - "$work/memory.txt" || proof_die 'external RAM disagreement'
    cp "$work/image.txt" "$work/memory.txt" "$data/"
    cp "$work/keys.json" "$data/registers.json"
    cp "$work/schedule.json" "$data/programs.json"
    observer "$work/observer.c"
    keys=$(proof_archive count "$work/keys.json")
    programs=$(proof_archive count "$work/schedule.json")
    initial=$(proof_archive count "$work/image.json")
    jq -acS 'group_by(.)|map({key:.[0],value:length})|from_entries' "$work/ordered.json" >"$work/outcomes.json"
    json "$work/report" "{\"model\":\$1/model,\"object\":\$1/object,\"driver\":#2,\"target\":#3,\"observed\":#4,
        \"entries\":#5,\"inputs\":#6,\"native\":\$7/0,\"changes\":\$7/2,\"controls\":\$8,\"outcomes\":\$9,
        \"ram\":\$10,\"interpreter\":\$11,\"programs\":$programs,
        \"registers\":$keys,\"initial_bytes\":$initial,
        \"comparisons\":$((ordered*keys))}" "$(joint_profile policy)" "$work/driver.c" "$work/plugin.ml" \
        "$work/observer.c" "$work/controls" "$work/inputs" "$work/expanded" "$work/reasons.json" \
        "$work/outcomes.json" "$work/ram.json" "$work/totals"
    echo "$ordered executions $((ordered*keys)) register comparisons $(counts "$work/ram.json")"
    published Report "$execution"
}

decoded() {
    atomic_inputs
    sail_inputs
    take "$opt_execution/report.json" "$work/tmp/base" 1048576 "$execution"
    pin=$(proof_value "$work/tmp/base" /files/seeds.txt)
    take "$opt_execution/seeds.txt" "$work/seeds.txt" 1048576 "$pin"
    if [ -n "$opt_out" ]; then
        [ -n "$opt_build" ] && [ -n "$opt_gmp" ] && [ -n "$opt_switch" ] && [ -n "$opt_z3" ] ||
            proof_die 'supply --build --gmp --switch and --z3'
        compiled
        reduced
        cmp -s "$data/seeds.txt" "$work/seeds.txt" || proof_die 'initial register mismatch'
        interpreted "$data/bank.txt"
    else
        recorded 2097152 "$atomic" bank.txt native.txt verdicts.txt sail.txt
        cp "$work/seeds.txt" "$data/"
    fi
    expanded 'incomplete or failed atomic endpoints'
    [ "$(jq 'length==528 and all(.=="ok")' "$work/ordered.json")" = true ] ||
        proof_die 'incomplete or failed atomic endpoints'
    proof_call "$work/predicted" atomic_trials predict "$stage/source.sail" "$data/seeds.txt"
    proof_split "$work/predicted" "$work/metadata" "$work/tmp/rest"
    proof_split "$work/tmp/rest" "$work/foreseen" "$work/tmp/expected"
    cmp -s "$work/tmp/expected" "$data/bank.txt" || proof_die 'independent atomic result'
    traffic atomic-memory
    cmp -s "$work/events" "$work/foreseen" && cmp -s "$work/memory.txt" "$data/sail.txt" ||
        proof_die 'atomic RAM mismatch'
    proof_call "$work/totals" atomic_trials verdicts "$data/verdicts.txt"
    rm "$data/seeds.txt"
    cp "$work/image.txt" "$data/"
    keys=$(proof_archive count "$work/keys.json")
    comparisons=$(($(jq '.[0]|length' "$work/requests.json")*keys))
    json "$work/report" "{\"model\":\$1/model,\"object\":\$1/object,\"driver\":#2,\"target\":#3,
        \"execution\":\"$execution\",\"seeds\":#4,\"inputs\":#5,\"native\":\$6/0,\"changes\":\$6/2,
        \"patterns\":\$7/0,\"counts\":\$7/1,\"ram\":\$8,\"comparisons\":$comparisons,\"interpreter\":\$9}" \
        "$(joint_profile policy)" "$work/driver.c" "$work/plugin.ml" "$work/seeds.txt" "$work/inputs" \
        "$work/expanded" "$work/metadata" "$work/ram.json" "$work/totals"
    published '528 atomic decode and execution cases' "$atomic"
}

# Prove the sparse storage model on the recorded memory of execute.
storage() {
    if [ -n "$opt_out" ]; then
        [ -n "$opt_lean_bin" ] && [ -n "$opt_gmp" ] && [ -n "$opt_build" ] || proof_die 'supply fresh paths'
    else [ -z "$opt_lean_bin" ] || proof_die 'supply fresh paths'
    fi
    plan=$here/storage_trials/proof.json
    take "$opt_execution/report.json" "$work/tmp/base" 1048576 "$execution"
    pin=$(proof_value "$work/tmp/base" /files/image.txt)
    take "$opt_execution/image.txt" "$work/image" 2097152 "$pin"
    pin=$(proof_value "$work/tmp/base" /files/memory.txt)
    take "$opt_execution/memory.txt" "$work/valid" 2097152 "$pin"
    proof_call "$work/tmp/samples" storage_trials probe
    [ "$(($(wc -c <"$work/tmp/samples")))" = "$((6240*34))" ] || proof_die 'storage corpus size'
    head -c "$((6240*24))" "$work/tmp/samples" >"$work/samples"
    tail -c "$((6240*10))" "$work/tmp/samples" >"$work/reference"
    concrete_inputs
    if [ -n "$opt_archive" ]; then take "$opt_archive/probe.bin" "$data/probe.bin" 1048576
    else
        joint_verify policy "$opt_build" "$stage"
        program=$(concrete_link "$opt_gmp" "$here/closure_storage.c" storage) || exit 1
        feed "$work/samples" "${program%/*}" 60 "$program" >"$data/probe.bin" 2>"$work/tmp/stderr" ||
            proof_die 'storage probe failed'
        [ ! -s "$work/tmp/stderr" ] || proof_die 'storage probe diagnostics'
    fi
    cmp -s "$data/probe.bin" "$work/reference" || proof_die 'RAM and tag probe'
    mkdir "$work/edits" "$work/sources"
    set -- "$work/image" "$work/valid"
    count=0
    edits=$(jq -r '.edits[]' "$plan")
    for name in $edits; do
        proof_call "$work/edits/$name" storage_trials "$name" "$work/valid"
        count=$((count+1))
        set -- "$@" "$work/edits/$name"
    done
    [ "$(for name in "$work/valid" "$work/edits"/*; do sha "$name"; echo; done | sort -u | awk 'END { print NR }')" = 8 ] ||
        proof_die 'redundant control'
    order=$(jq -r '.modules[]' "$plan")
    for name in $order; do cp "$here/$name.lean" "$work/sources/"; done
    if [ -n "$opt_archive" ]; then take "$opt_archive/execution.txt" "$data/execution.txt" 4096
    else
        lean=$(CDPATH='' cd -- "$opt_lean_bin" && pwd -P) || exit 1
        concrete_runner "$work/sources" "$order" "$here/ClosureRunner.lean" "$data/execution.txt" "$@"
    fi
    { echo 'accepted 27818'; awk -v n="$count" 'BEGIN { for (i=0;i<n;i++) print "rejected" }'; } |
        cmp -s - "$data/execution.txt" || proof_die "RAM execution $(cat "$data/execution.txt")"
    proof_call "$work/tmp/loops" storage_trials inspect "$stage/lib/rts.c" "$here/storage_trials/Layout.c.in"
    set --
    for name in $edits; do
        pin=$(sha "$work/edits/$name")
        printf '"%s"\n' "$pin" >"$work/tmp/edit.$name"
        set -- "$@" "$name" "$work/tmp/edit.$name"
    done
    proof_archive object "$@" >"$work/tmp/mutations"
    json "$work/info" "{\"changed_loops\":$(($(cat "$work/tmp/loops"))),\"runtime\":\$1/runtime/rts.c,
        \"object\":\$1/object,\"execution\":\"$execution\",\"probe\":6240,\"driver\":#2,\"inputs\":#3,\"ram\":#4,
        \"image\":#5,\"mutations\":\$6}" "$(joint_profile policy)" "$here/closure_storage.c" "$work/samples" \
        "$work/valid" "$work/image" "$work/tmp/mutations"
    proof_place "$here/ClosureRunner.lean" ClosureRunner.lean
    pin=$(proof_value "$plan" /report)
    concrete_seal "$pin" "$work/info" "$plan" controls "$work/sources"
}

concrete_inputs() {
    mkdir "$stage"
    joint_stage policy "$opt_packet" "$opt_arm" "$stage"
}

# Bind the eleven atomic operations of both sources to their proof.
bindings() {
    plan=$here/atomic_bindings/proof.json
    concrete_inputs
    LC_ALL=C awk '
        !on { i = index($0,"function MemAtomic ("); if (!i) next; on = 1; $0 = substr($0,i) }
        { j = index($0,"val IsD128Enabled :"); if (j) { printf "%s", substr($0,1,j-1); done = 1; exit } print }
        END { exit !done }' "$stage/source.sail" >"$work/atomic.sail" || proof_die 'substring not found'
    sed -n '267650,268125p' "$stage/armv9.c" >"$work/tmp/atomic"
    head -c "$(($(wc -c <"$work/tmp/atomic")-1))" "$work/tmp/atomic" >"$work/atomic.c"
    proof_call "$work/tmp/bound" atomic_bindings "$work/atomic.sail" "$work/atomic.c" \
        "$here/atomic_bindings/Cases.lean.in"
    mkdir "$work/sources"
    proof_split "$work/tmp/bound" "$work/tmp/operations" "$work/sources/ClosureAtomicCases.lean"
    json "$data/operations.json" "\$1" "$work/tmp/operations"
    order=$(jq -r '.modules[]' "$plan")
    for name in $order ClosureAtomic; do cp "$here/$name.lean" "$work/sources/"; done
    cases=$(proof_archive count "$data/operations.json" /c)
    json "$work/info" "{\"model\":\$1/model,\"sail\":#2,\"generated\":#3,
        \"cases\":$cases,\"sourceMutations\":4}" \
        "$(joint_profile policy)" "$work/atomic.sail" "$work/atomic.c"
    pin=$(proof_value "$plan" /report)
    concrete_seal "$pin" "$work/info" "$plan" controls "$work/sources"
}

case $mode in
--run-storage) storage ;;
--run-atomic-proof) bindings ;;
--run-atomic) decoded ;;
*) execute ;;
esac
finished=yes
