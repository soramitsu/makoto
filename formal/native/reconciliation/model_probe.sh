# Compile a generated Arm model with one of the C observers. Source this
# file after proof_host.sh. The Makoto readers check the observations.

# probe_pinned OUTPUT FILE LIMIT SHA256
probe_pinned() {
    name=${2##*/}
    proof_reader path_controls
    "$reader" file "$2" "$3" >"$1" 2>/dev/null || proof_die "invalid input $name"
    [ "$(proof_archive digest "$1")" = "$4" ] || proof_die "different input $name"
}

# probe_sources snapshot|regenerated lists the files of one Sail library.
probe_sources() {
    jq -r --arg p "$1" '.[$p] | to_entries[] | "\(.value) \(.key)"' "$here/regenerated_branches/runtime.json" \
        >"$work/tmp/runtime"
}

# probe_runtime DIRECTORY FOLDER snapshot|regenerated copies the library.
probe_runtime() {
    probe_sources "$3"
    while read -r pin name; do probe_pinned "$2/$name" "$1/$name" 1048576 "$pin"; done <"$work/tmp/runtime"
}

# probe_text prints a JSON document the way the earlier reports did.
probe_text() {
    jq -r 'def show:
        if type == "object" then "{" + (to_entries | map("\u0027" + .key + "\u0027: " + (.value | show)) | join(", ")) + "}"
        elif type == "array" then "[" + (map(show) | join(", ")) + "]"
        elif type == "string" then "\u0027" + . + "\u0027"
        elif . == null then "None" elif . == true then "True" elif . == false then "False"
        else tostring end;
        show' "$1"
}

# probe_model FILE OUTPUT snapshot|regenerated reads the pinned model.
probe_model() {
    if [ "$3" = regenerated ]; then
        probe_pinned "$2" "$1" 536870912 ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748
        return
    fi
    probe_pinned "$work/tmp/archive" "$1" 20971520 44b10531cb18ebbaebf8ac63f1b7a2f73950e693aeef874f216e759f31463d6e
    gzip -dc "$work/tmp/archive" >"$2" || exit 1
    [ "$(proof_archive digest "$2")" = d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa ] ||
        proof_die 'different snapshot C'
}

# probe_object FOLDER MODEL GMP [OBJECT]
# Leave armv9.o in FOLDER. A local object needs the same model next to it.
probe_object() {
    if [ -n "${4:-}" ]; then
        [ -e "$4" ] || proof_die 'bad local object'
        beside=$(CDPATH='' cd -- "$(dirname -- "$4")" && pwd -P)
        cmp -s "$beside/armv9.c" "$2" || proof_die 'different input armv9.c'
        proof_reader path_controls
        "$reader" file "$beside/${4##*/}" 536870912 >"$1/armv9.o" 2>/dev/null || proof_die 'bad local object'
        return
    fi
    [ "$2" = "$1/armv9.c" ] || cp "$2" "$1/armv9.c"
    (cd "$1" && clang -I "$3/include" -DHAVE_SETCONFIG -O0 -w -Dmain=armv9main -c armv9.c) || exit 1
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
        done <"$work/tmp/runtime"
        clang -I "$gmp/include" -DHAVE_SETCONFIG -O2 $flags -o "$output" "$source" armv9.o "$@" \
            -L "$gmp/lib" -lgmp -lz
    ) || exit 1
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
    jq -acS . "$work/tmp/observed" >"$work/tmp/canonical"
    proof_call "$work/tmp/reply" branch_trials "$mode" "$work/tmp/canonical"
    trusted=false
    [ -z "${7:-}" ] || trusted=true
    jq -nS --slurpfile observed "$work/tmp/observed" --arg model "$(proof_archive digest "$2")" \
        --slurpfile runtime "$here/regenerated_branches/runtime.json" --arg profile "${8:-$4}" \
        --arg requests "$(proof_archive digest "$3")" --argjson trusted "$trusted" \
        --arg object "$(proof_archive digest "$folder/armv9.o")" --arg probe "$(proof_archive digest "$folder/probe.c")" \
        --arg adapter "$(proof_archive digest "$folder/vector_sail.c")" '
        {observed: $observed[0], model: $model, runtime: $runtime[0][$profile], requests: $requests,
         trusted_object: $trusted, object: $object, probe: $probe, adapter: $adapter}' >"$6"
}
