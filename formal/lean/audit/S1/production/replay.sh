# The driver has already checked the module names, the exact plan order and
# the theorem identifiers. Resolve each support module in the trusted checkout.
stage_support() {
    local name rel source
    while IFS= read -r name; do
        rel=${name//./\/}.lean
        case "$name" in
            Makoto.Prelude|Makoto.V2|Makoto.Proof.Termination|audit.NativeProof.*)
                source="$lean/$rel" ;;
            CoreJson|AxiomCheck) source="$s1/../NativeProof/$rel" ;;
            CoreBytes) source="$root/formal/native/windows/$rel" ;;
            *) echo "Unsupported S1 support module $name" >&2; return 1 ;;
        esac
        mkdir -p "$(dirname "$directory/$rel")"
        cp "$source" "$directory/$rel"
    done < "$1"
}

stage_modules() {
    local name
    local files=()
    while IFS= read -r name; do
        [[ $name =~ ^[a-zA-Z_][a-zA-Z_0-9]*$ ]] || return 1
        files+=("$s1/$name.lean")
    done < "$1"
    cp "${files[@]}" "$directory/"
}

replay() (
    local name=$1 support=${2:-0} rel
    rel=${name//./\/}
    local flags=(-DwarningAsError=true -s 131072 -j 2)
    if (( ! support )); then flags+=(-DautoImplicit=false); fi
    echo "Checking $name"
    cd "$directory"
    export LEAN_PATH="$directory"
    lean "${flags[@]}" -o "$rel.olean" "$rel.lean"
    leanchecker "$name"
)

# A later wave never starts until Lean and leanchecker have both succeeded
# for all current prerequisites. Wait for already running workers on failure.
finish_group() {
    local pid failed=0
    for pid in "${pending[@]+"${pending[@]}"}"; do
        wait "$pid" || failed=1
    done
    pending=()
    return "$failed"
}

replay_group() {
    local names=$1 limit=$2 parallel=0 previous=-1 wave support name active=0
    local pending=()
    if (( limit > 1 )); then parallel=1; fi
    "$driver" schedule "$directory" "$names" "$work/support" "$parallel" > "$work/schedule"
    while read -r wave support name; do
        if (( ! parallel )); then
            replay "$name" "$support"
            continue
        fi
        if (( wave != previous || active >= limit )); then
            finish_group
            active=0
        fi
        replay "$name" "$support" < /dev/null &
        pending+=("$!")
        active=$((active+1))
        previous=$wave
    done < "$work/schedule"
    finish_group
}

prepare_modules() {
    cat "$work/support" "$work/modules" > "$work/initial"
    cat "$work/initial" "$work/generated" > "$work/all-modules"
    "$driver" schedule "$directory" "$work/all-modules" "$work/support" 0 > /dev/null
    stage_support "$work/support"
    stage_modules "$work/modules"
    replay_group "$work/initial" "$jobs"
}

replay_corpus() (
    "$driver" corpus "$root/crates/makoto-core/tests/golden" "$directory" > "$work/corpus"
    cp "$s1/SchemaCorpus.lean" "$directory/"
    local files=() path
    while IFS= read -r path; do files+=("$path"); done < "$work/corpus"
    cd "$directory"
    LEAN_PATH="$directory" lean -DautoImplicit=false -DwarningAsError=true -s 131072 \
        --run SchemaCorpus.lean "${files[@]}"
)

replay_plan() {
    local fixture="$s1/render/fixtures" replay="$s1/render/fixtures/Replay.json" family
    case "$scope" in
        plain|controls)
            family_inputs
            for family in Extended Tuple Mutable Control Projection Linear Dynamic SignedScale SignedSlice DualSlice; do
                "$renderer" --plan "$fixture/$family.json" > "$work/$family.rows"
            done ;;
        worker)
            generate worker "$directory" "$release" 1 "$verify" "$root"
            cp "$directory/worker.json" "$work/" ;;
        reserve)
            "$driver" reserve-plan "$replay" "$fixture/Modules.json" "$fixture/Reservation.json" > "$work/reserve"
            "$renderer" --reserve-plan "$work/reserve" > "$work/reserve.rows" ;;
    esac
    "$driver" replay-plan "$scope" "$replay" "$fixture/Modules.json" "$work" > "$work/summary"
}

replay_all() {
    local name
    replay_corpus
    if (( controls )); then
        generate loans "$directory" "$release" 1 "$verify" "$root"
        replay LoanMatrix
        generate drops "$directory" "$release" 1 "$verify" "$root"
        replay DropMatrix
    fi
    generate all "$directory" "$release" "$controls" "$verify" "$root"
    for name in HostTable HostObserved HeapCalls Observed ScalarObserved FlowObserved Accumulator; do replay "$name"; done
    replay_group "$work/generated" "$jobs"
    if (( controls )); then replay FlowControls; fi
    cp "$s1/Release.lean" "$directory/"
    replay Release
    if (( controls )); then
        cp "$s1/Mutations.lean" "$directory/"
        replay Mutations
    fi
}

replay_scope() {
    replay_plan
    prepare_modules
    case "$scope" in
        drops)
            generate drops "$directory" "$release" 0 0 "$root"
            replay DropMatrix ;;
        heap|reserve)
            generate heap "$directory" "$release" 1 "$verify" "$root"
            if [[ $scope == reserve ]]; then
                "$renderer" --reserve-site "$directory/HeapCalls.lean" "$s1/ReserveSite.lean.inc" > "$work/extended"
                mv "$work/extended" "$directory/HeapCalls.lean"
            fi
            replay HeapCalls
            if [[ $scope == reserve ]]; then
                stage_modules "$work/owners"
                replay_group "$work/owners" 1
            fi ;;
        worker)
            replay TaskFixture
            replay TaskVariants ;;
        plain|controls) replay_all ;;
        *) return 2 ;;
    esac
    cp "$work/Audit.lean" "$directory/"
    replay Audit
    cat "$work/summary"
}
