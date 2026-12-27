context() {
    read -r name caller grain < "$folder/ordinary.info"
    shift_arg='' integer='' declared='' capture='' args='' slot=0
    module=ParallelMixLanes
    params='(keys : Nat → Word)' inputs=keys mask='keys j' guard=paired key='(xs 1)' lane_key='(fun _ => xs 1)'
    if [[ $arity == 1 ]]; then
        params='(seed : Word)' inputs=seed mask=seed guard=scalar key=seed lane_key=seed
        capture=' (seed : Word)' args=' seed' slot=1
    fi
    if ((runtime)); then
        module=ParallelRuntimeMixLanes
        shift_arg=' shift' integer=' (shift.val : Int)' declared=' _ _ shift'
        capture+=' (shift : Fin 64)' params+=' (shift : Fin 64)' args+=' shift'
    fi
}

arguments() {
    local offset=$1 keys=seed
    if [[ $arity == 2 ]]; then keys="(fun j => m (src 1 + $offset))"; fi
    printf '(fun j => m (src 0 + %s)) %s%s' "$offset" "$keys" "$shift_arg"
}

map_proof() {
    local width steps start offset
    start=$(arguments '(start + j)')
    offset=$(arguments '(first.toNat + (i + BitVec.ofNat 64 j).toNat)')
    for width in 8 1; do
        render Group "width=$width" "arity=$arity" "capture=$capture" "args=$args" "local=$offset" "global=$start"
        echo
    done
    steps=$(grep -c '^  let t' "$folder/group1")
    render Map "arity=$arity" "mask=$key" "shift=$shift_arg" "guard=$guard" "args=$args" "capture=$capture" \
        "lane_args=(fun _ => xs 0) $lane_key$shift_arg" "steps=$steps" "grain=$grain"
}

groups() {
    local width expr
    render Header "module=$module"
    expr=$(arguments '(start + j)')
    for width in 8 1; do
        "$driver" group "$1" "$arity" "$runtime" "$width" > "$folder/group$width"
        cat "$folder/group$width"
        render Store "width=$width" "arity=$arity" "capture=$capture" "params=$params" "inputs=$inputs$shift_arg" \
            "mask=$mask" "integer=$integer" "declared=$declared" "arguments=${expr// m (/ mem (}" "key=$key$shift_arg"
    done
}

lane_control() {
    local label=$1 width=$2 lane=$3 file=$folder/Mutated$1.lean line keys=5 count='' value=5
    if [[ $arity == 2 ]]; then keys='(fun j => BitVec.ofNat 64 (5 + 7*j))'; value=$((5+7*lane)); fi
    if ((runtime)); then count=' 32'; fi
    if [[ $label == TailValue ]]; then
        sed '/^    for (; i < count; ++i) {/q' "$body" > "$folder/changed"
        sed '1,/^    for (; i < count; ++i) {/d' "$body" > "$folder/tail"
        edit "$folder/tail" "$4" "$5" >> "$folder/changed"
    else
        edit "$body" "$4" "$5" > "$folder/changed"
    fi
    groups "$folder/changed" > "$file"
    echo 'end Callback' >> "$file"
    line=$(awk -v def="group${width}_source" '$1=="theorem" && $2==def{inside=1} inside && $1=="rfl" {print NR;exit}' "$file")
    [[ -n $line ]] || abort 'changed group proof not found'
    echo "$label $line" >> "$folder/controls"
    {
        render Header "module=$module"
        cat "$folder/group$width"
        render Counterexample "lane=$lane" "input=$((lane+3))" "width=$width" "keys=$keys" "mask=$value" "count=$count"
    } > "$folder/Witness$label.lean"
}

write_proofs() {
    local body=$folder/ordinary.callback
    groups "$body" > "$folder/Stores.lean"
    map_proof > "$folder/map"
    fallback > "$folder/fallback"
    {
        cat "$folder/map"
        echo
        cat "$folder/fallback"
        echo 'end Callback'
    } >> "$folder/Stores.lean"
    : > "$folder/controls"
    if [[ $arity == 1 ]]; then
        if (( !runtime )); then
            edit "$body" 't1_5 = (uint64_t)(t0_5 >> UINT64_C(30))' 't1_5 = (uint64_t)(t0_5 >> UINT64_C(030))' > "$folder/octal"
            refuse 'shift outside the defined C word operations' group "$folder/octal" 1 0 8
        fi
        lane_control Multiplier 8 5 't3_5 = (uint64_t)(t2_5 * UINT64_C(13787848793156543929))' 't3_5 = (uint64_t)(t2_5 * UINT64_C(13787848793156543927))'
    else
        lane_control Key 8 6 'x1_6 = src1[i + 6]' 'x1_6 = src1[i + 7]'
    fi
    lane_control TailValue 1 0 'dst[i + 0] = (uint64_t)t32_0' 'dst[i + 0] = (uint64_t)t30_0'
    if ((runtime)); then
        lane_control ShiftMask 8 5 "t1_5 = (uint64_t)(t0_5 >> (a$slot & 63U))" "t1_5 = (uint64_t)(t0_5 >> (a$slot & 31U))"
    fi
}
replay_cases() {
    local label line
    prove "$folder" Stores
    prove "$folder" ControlWitnesses
    while read -r label line; do
        reject "$folder" "Mutated$label" "$line"
        prove "$folder" "Witness$label"
    done < "$folder/controls"
    echo "$variant shift, $arity input stream(s): both caller models replayed against the ascending mix_word fold on flat word memory, with $((runtime+2)) lane counterexamples"
}
