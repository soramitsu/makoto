#!/usr/bin/env bash
# The candidate must fail at the specified boundary. A prior passing
# replay has already checked every unmodified release and imported object.
refused_by() {
    local rc=0
    "$@" >"$folder/output" 2>"$folder/error" || rc=$?
    if [[ $rc != 1 ]]; then
        echo "Unexpected status for $label at $1" >&2
        return 1
    fi
}

link_control() {
    local label=$1 file=$2 folder=$job/links/$1
    local variant=$folder/files stage=$folder/stage
    mkdir -p "$variant" "$stage"
    cp -R "$archive/steps" "$variant/"
    cp "$archive/toolchain.json" "$archive/kernel.json" "$variant/"
    "$S1_DATA" alter "$label" "$archive/$file" >"$variant/$file"
    case $label in
        OtherCore|OtherSource)
            refused_by "$S1_DATA" ofuda "$variant" steps "$stage"
            return ;;
    esac
    "$S1_DATA" ofuda "$variant" steps "$stage" >"$stage/counts"
    case $label in
        OtherOrder|OtherStatement)
            refused_by "$SCALAR_SOURCES" --mixed "$stage/3.goal.json" ;;
        OtherRow)
            "$KERNEL_CASES" matrix "$stage/0.matrix" >"$stage/actual"
            refused_by "$S1_DATA" observation "$stage/0.expected" "$stage/actual" ;;
        Assumption|ReverseWeight)
            cp "$job/steps/domain" "$stage/domain"
            refused_by "$S1_DATA" check "$stage" ;;
        OtherKernel)
            : >"$stage/empty"
            refused_by "$KERNEL_MODEL" pinned "$stage/frame" \
                "$kernel_source" "$stage/empty" "$stage" ;;
        *) return 1 ;;
    esac
}

data_links() {
    link_control ReverseWeight steps/3.cert
    link_control OtherOrder steps/3.goal.json
    link_control OtherStatement steps/3.goal.json
    link_control OtherRow steps/0.goal.json
    link_control OtherSource toolchain.json
    link_control OtherCore steps/core.json
    link_control Assumption steps/ofuda.json
    link_control OtherKernel kernel.json
}

exercise_data() (
    cd "$tree"
    export LEAN_PATH=$tree LEAN_NUM_THREADS=1
    ulimit -s "$(ulimit -H -s)"
    lean -j1 -s131072 -M6800 --run DataCertVM.lean "$@" 2>&1
)

evidence_control() {
    local label=$1 folder=$work/changed/$1 input=3.cert rc=0
    mkdir -p "$folder"
    cp "$archive/steps/"* "$folder/"
    case $label in
        SwappedFiles)
            cp "$archive/steps/4.cert" "$folder/3.cert"
            cp "$archive/steps/3.cert" "$folder/4.cert" ;;
        OtherWeight|OtherTerm|LongerFile)
            if [[ $label == OtherTerm ]]; then input=goals.txt; fi
            "$S1_DATA" alter "$label" "$archive/steps/$input" >"$folder/$input" ;;
        *) return 1 ;;
    esac
    exercise_data release "$folder" twice >"$job/$label.log" || rc=$?
    [[ $rc == 1 ]] || { tail -c 3000 "$job/$label.log" >&2; return 1; }
    "$S1_DATA" differences "$job/steps/want" "$job/$label.log" >"$job/$label.json"
}

proof_control() (
    local label=$1 first=$2 last=$3 name source
    local folder=$work/proofs/$label
    mkdir -p "$folder"
    cd "$folder"
    export LEAN_NUM_THREADS=1 LEAN_PATH="$folder:$tree"
    if [[ $first == DataCertEvidence ]]; then
        "$S1_DATA" flip "$label" "$tree/$first.lean" "$plan" >complete
    else
        "$RAW_RUNS" "$tree/$first.lean" lean-edit "$controls" "$label" >edited
        if [[ $first == "$last" ]]; then
            cp edited complete
        else
            printf '%s\n' "$first" >first
            printf '%s\n' "$last" >last
            "$S1_PACKAGE" affected "$job/all" first >affected
            "$S1_PACKAGE" closure "$job/all" last >required
            "$S1_DATA" path "$plan" affected required >route
            [[ $(head -n 1 route) == "$first" && $(tail -n 1 route) == "$last" ]] || exit 1
            while IFS= read -r name; do
                if [[ $name == "$last" ]]; then break; fi
                source=$tree/$name.lean
                if [[ $name == "$first" ]]; then source=edited; fi
                cp "$source" "$name.lean"
                lean -j1 -s131072 -M6800 -o "$name.olean" "$name.lean" </dev/null >"$name.log" 2>&1 ||
                    { tail -c 1800 "$name.log" >&2; exit 1; }
            done <route
            cp "$tree/$last.lean" complete
        fi
    fi
    "$RAW_RUNS" complete theorem "$controls" "$label" >"$last.lean"
    if lean -j1 -s131072 -M6800 "$last.lean" >failure.log 2>&1; then
        echo "Accepted $label" >&2
        exit 1
    fi
    "$RAW_RUNS" complete theorem "$controls" "$label" failure.log >verdict ||
        { tail -c 1800 failure.log >&2; exit 1; }
)

proof_batch() {
    local id failed=0
    for id in "${running[@]}"; do wait "$id" || failed=1; done
    running=()
    [[ $failed == 0 ]]
}

proof_controls() {
    local label first last
    local running=()
    "$S1_DATA" controls "$controls" >"$job/control-list"
    while read -r label first last; do
        proof_control "$label" "$first" "$last" </dev/null &
        running+=("$!")
        if (( ${#running[@]} >= jobs )); then proof_batch; fi
    done <"$job/control-list"
    if (( ${#running[@]} )); then proof_batch; fi
    while read -r label first last; do
        cat "$work/proofs/$label/verdict"
    done <"$job/control-list" | tee "$job/rejected"
    cmp "$job/rejected" "$job/answers"
}
