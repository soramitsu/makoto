# Compile a generated Arm model with one of the C observers. The Makoto
# readers check the observations. This file only defines functions. Source
# it after proof_host.sh, with
#   here   this folder
#   work   a private folder with the subfolder tmp, as proof_start makes it
# proof_host.sh finds the readers path_controls, proof_archive,
# sail_snapshot and branch_trials. A GMP folder holds include and lib and
# is an absolute path, because clang runs in the folder of the model.
#
# A failed step prints its reason and leaves the shell with status 1, also
# when the caller runs the function in a condition. Call it in a subshell
# to go on after a refusal.

# probe_digest FILE prints the SHA-256 digest of FILE. An empty answer
# would otherwise look like a different file or enter a report.
probe_digest() {
    probe_sum=$(proof_archive digest "$1") || exit 1
    case $probe_sum in *[!0-9a-f]*) probe_sum='' ;; esac
    [ "${#probe_sum}" = 64 ] || proof_die "proof_archive gave no digest of ${1##*/}"
    echo "$probe_sum"
}

# probe_written REASON FILE... requires the files that a reader has to
# write. Such a reader prints nothing, so status 0 alone shows no result.
probe_written() {
    missing=$1
    shift
    for path do [ -s "$path" ] || proof_die "$missing"; done
}

# probe_pinned OUTPUT FILE LIMIT SHA256
# Only a refusal of the reader or another digest names the file. A reader
# that did not run says nothing about it.
probe_pinned() {
    name=${2##*/}
    proof_reader path_controls
    if ! why=$("$reader" file "$2" "$3" 2>&1 >"$1"); then
        [ "$why" = 'invalid file' ] || proof_die "path_controls did not run: $why"
        proof_die "invalid input $name"
    fi
    [ -s "$1" ] || [ ! -s "$2" ] || proof_die "path_controls gave no bytes of $name"
    found=$(probe_digest "$1") || exit 1
    [ "$found" = "$4" ] || proof_die "different input $name"
}

# probe_sources snapshot|regenerated lists the files of one Sail library.
probe_sources() {
    jq -r --arg p "$1" '.[$p] | to_entries[] | "\(.value) \(.key)"' "$here/regenerated_branches/runtime.json" \
        >"$work/tmp/runtime" || exit 1
}

# probe_runtime DIRECTORY FOLDER snapshot|regenerated copies the library.
probe_runtime() {
    probe_sources "$3"
    while read -r pin name; do
        probe_pinned "$2/$name" "$1/$name" 1048576 "$pin"
    done <"$work/tmp/runtime" || exit 1
}

# probe_text prints a JSON document the way the earlier reports did.
probe_text() {
    jq -r 'def show:
        if type == "object" then "{" + (to_entries | map("\u0027" + .key + "\u0027: " + (.value | show)) | join(", ")) + "}"
        elif type == "array" then "[" + (map(show) | join(", ")) + "]"
        elif type == "string" then "\u0027" + . + "\u0027"
        elif . == null then "None" elif . == true then "True" elif . == false then "False"
        else tostring end;
        show' "$1" || exit 1
}

# probe_model FILE OUTPUT snapshot|regenerated reads the pinned model.
probe_model() {
    if [ "$3" = regenerated ]; then
        probe_pinned "$2" "$1" 536870912 ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
        return
    fi
    probe_pinned "$work/tmp/archive" "$1" 20971520 44b10531cb18ebbaebf8ac63f1b7a2f73950e693aeef874f216e759f31463d6e
    gzip -dc "$work/tmp/archive" >"$2" || exit 1
    found=$(probe_digest "$2") || exit 1
    [ "$found" = d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa ] ||
        proof_die 'different snapshot C'
}

# probe_object FOLDER MODEL GMP [OBJECT]
# Leave armv9.o in FOLDER. A local object needs the same model next to it.
probe_object() {
    if [ -n "${4:-}" ]; then
        [ -e "$4" ] || proof_die 'bad local object'
        beside=$(dirname -- "$4") || exit 1
        beside=$(CDPATH='' cd -- "$beside" && pwd -P) || exit 1
        cmp -s "$beside/armv9.c" "$2" || proof_die 'different input armv9.c'
        proof_reader path_controls
        "$reader" file "$beside/${4##*/}" 536870912 >"$1/armv9.o" 2>/dev/null || proof_die 'bad local object'
        [ -s "$1/armv9.o" ] || [ ! -s "$4" ] || proof_die 'bad local object'
        return
    fi
    [ "$2" = "$1/armv9.c" ] || cp "$2" "$1/armv9.c" || exit 1
    (cd "$1" && clang -I "$3/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c) || exit 1
    probe_written 'the compiler wrote no armv9.o' "$1/armv9.o"
}

# probe_link FOLDER GMP OUTPUT SOURCE [FLAG...] links an observer with the
# compiled model and every C file of the library in FOLDER.
probe_link() {
    folder=$1 gmp=$2 output=$3 source=$4
    shift 4
    (
        cd "$folder" || exit 1
        flags=$*
        set --
        while read -r pin name; do
            case $name in *.c) set -- "$@" "$name" ;; esac
        done <"$work/tmp/runtime" || exit 1
        clang -I "$gmp/include" -DHAVE_SETCONFIG -O2 $flags -o "$output" "$source" armv9.o "$@" \
            -L "$gmp/lib" -lgmp -lz
    ) || exit 1
    probe_written "the compiler wrote no $output" "$folder/$output"
}

# probe_digests FOLDER OUTPUT lists the digest of every file in FOLDER.
probe_digests() {
    for path in "$1"/*; do
        if [ ! -d "$path" ]; then
            pin=$(probe_digest "$path") || exit 1
            echo "$pin ${path##*/}"
        fi
    done >"$work/tmp/digests" || exit 1
    jq -acRnS '[inputs | split(" ") | {(.[1]): .[0]}] | add' "$work/tmp/digests" >"$2" || exit 1
}

# probe_instrument FOLDER wraps the byte reads and writes of its rts.c.
probe_instrument() {
    proof_reader sail_snapshot
    "$reader" instrument "$1/rts.c" >"$work/tmp/rts" || proof_die 'changed observation site'
    probe_written 'changed observation site' "$work/tmp/rts"
    mv "$work/tmp/rts" "$1/rts.c" || exit 1
}

# probe_adapter FOLDER continuous|segmented
# Write kind.h and arm_snapshot.h for the model in FOLDER and add the
# observer sources of this checkout.
probe_adapter() {
    proof_reader sail_snapshot
    "$reader" adapter "$1/armv9.c" "$1" || proof_die 'missing branch type'
    probe_written 'missing branch type' "$1/kind.h" "$1/arm_snapshot.h"
    probe_sites "$2" "$1"
}

# probe_sites continuous|segmented FOLDER writes the observer sources.
probe_sites() {
    proof_reader sail_snapshot
    "$reader" "$1" "$here" "$2" || proof_die 'changed observation site'
    for name in vector_sail.c vector_trace.h regenerated_run.h step_stream.h; do
        probe_written 'changed observation site' "$2/$name"
    done
    [ "$1" != continuous ] || probe_written 'changed observation site' "$2/vector_continuous.h"
}

# probe_observer FOLDER RUNTIME PROFILE continuous|segmented
# Add the instrumented library and the step observer to the model in FOLDER.
probe_observer() {
    probe_runtime "$2" "$1" "$3"
    probe_instrument "$1"
    probe_adapter "$1" "$4"
}

# probe_steps FOLDER GMP continuous|segmented links the step observer with
# armv9.o and the library in FOLDER as FOLDER/sail-steps.
probe_steps() {
    (
        cd "$1" || exit 1
        gmp=$2
        set -- "$3"
        if [ "$1" = continuous ]; then set -- -DMAKOTO_SAIL_CONTINUOUS; else set --; fi
        set -- "$@" -O2 -o "$PWD/sail-steps" vector_sail.c armv9.o elf.c rts.c sail.c sail_failure.c
        if [ -f sail_config.h ]; then set -- "$@" sail_config.c cJSON.c; fi
        clang -I "$gmp/include" -DHAVE_SETCONFIG -DMAKOTO_SAIL_TRACE "$@" -L "$gmp/lib" -lgmp -lz
    ) || exit 1
    probe_written 'the compiler wrote no sail-steps' "$1/sail-steps"
}

# probe_entry FOLDER MODEL REQUESTS PROFILE GMP REPORT [OBJECT]
# Run the reset and instruction cases on the authenticated request stream.
# FOLDER holds the library and the adapter files. An eighth argument names
# the library when it differs from the profile of the model.
probe_entry() {
    folder=$1
    probe_pinned "$folder/probe.c" "$here/branch_trials/probe.c" 1048576 \
        78c597a07a5324ecc14721396f0b788767d17a19b97d8e999b0b8558ac59ff2b
    proof_call "$folder/kind.h" branch_trials enum "$2"
    probe_object "$folder" "$2" "$5" "${7:-}"
    aligned=0 mode=snapshot
    if [ "$4" = regenerated ]; then aligned=1 mode=current; fi
    probe_link "$folder" "$5" probe probe.c "-DALIGNED=$aligned"
    (cd "$folder" && ./probe <"$3" >"$work/tmp/observed") || exit 1
    probe_written 'the branch probe printed nothing' "$work/tmp/observed"
    jq -acS . "$work/tmp/observed" >"$work/tmp/canonical" || exit 1
    proof_call "$work/tmp/reply" branch_trials "$mode" "$work/tmp/canonical"
    trusted=false
    [ -z "${7:-}" ] || trusted=true
    : >"$work/tmp/digests" || exit 1
    for path in "$2" "$3" "$folder/armv9.o" "$folder/probe.c" "$folder/vector_sail.c"; do
        pin=$(probe_digest "$path") || exit 1
        echo "$pin" >>"$work/tmp/digests" || exit 1
    done
    jq -nS --slurpfile observed "$work/tmp/observed" --rawfile digests "$work/tmp/digests" \
        --slurpfile runtime "$here/regenerated_branches/runtime.json" --arg profile "${8:-$4}" \
        --argjson trusted "$trusted" '($digests | split("\n")) as $d |
        {observed: $observed[0], model: $d[0], runtime: $runtime[0][$profile], requests: $d[1],
         trusted_object: $trusted, object: $d[2], probe: $d[3], adapter: $d[4]}' >"$6" || exit 1
}
