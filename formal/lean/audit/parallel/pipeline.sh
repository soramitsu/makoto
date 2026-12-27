# A failed import must not count as rejection of the changed guard or range.
# Recheck the lifted source and locate the first error in the intended theorem.
reject_proof() (
    local dir=$1 source=$2 proof=$3 theorem=$4 diagnostic=$5 status=0 error line
    cp "$mode/audit/ParallelChunkWords.olean" "$dir/audit/"
    if [[ $proof == ParallelDispatch ]]; then cp "$mode/audit/ParallelMap.olean" "$dir/audit/"; fi
    cp "$mode/audit/$proof.lean" "$dir/audit/"
    export LEAN_PATH="$dir:$LEAN_PATH"
    prove "$dir" "audit/$source"
    (cd "$dir" && "$lean" -DwarningAsError=true "audit/$proof.lean") > "$dir/diagnostic.log" 2>&1 || status=$?
    error=$(grep -m1 -E "^audit/$proof\\.lean:[0-9]+:[0-9]+: error: " "$dir/diagnostic.log") || {
        cat "$dir/diagnostic.log" >&2; abort "wrong $proof failure"
    }
    line=$(cut -d: -f2 <<< "$error")
    if [[ $status != 1 || ${error#*: error: } != "$diagnostic"* ]] ||
       ! awk -v n="$line" -v theorem="$theorem" '
        $1=="theorem" && $2==theorem {start=NR; count++}
        start && !end && !NF {end=NR}
        END{exit !(count==1 && start<=n && n<end)}' "$dir/audit/$proof.lean"; then
        cat "$dir/diagnostic.log" >&2
        abort "unexpected rejection of $theorem"
    fi
    echo "$theorem (audit/$proof.lean:$line)"
)
alter_pair() {
    edit "$folder/ordinary.c" "$1" "$2" > "$control/a.c"
    edit "$folder/release.c" "$1" "$2" > "$control/b.c"
}
structural_refusal() {
    alter_pair "$1" "$2"
    if analyze "$control/a.c" "$control/b.c" "$dispatcher" "$control/altered" 2>"$control/log" ||
       ! grep -qF "$3" "$control/log"; then
        abort "expected $3"
    fi
}
pipeline_controls() {
    local control=$folder/pipeline-controls left=$mode/inputs1/ordinary.wrapper right=$mode/inputs2/ordinary.wrapper
    local guards ranges dir
    mkdir -p "$control"/{guard,worker}/audit
    structural_refusal "$tail_before" "$tail_after" 'changed callback loops'
    structural_refusal "$stride_before" "$stride_after" 'changed callback loops'
    structural_refusal "$base_before" "$base_after" 'changed slice base'
    structural_refusal '(*v0).len <= (*v1).len' '(*v0).len < (*v1).len' 'changed slice base'
    structural_refusal "$worker_before" "$worker_after" 'changed dispatcher'

    alter_pair "$guard_before" "$guard_after"
    dir=$control/guard
    analyze "$control/a.c" "$control/b.c" "$dispatcher" "$dir"
    if [[ $arity == 1 ]]; then left=$dir/ordinary.wrapper; else right=$dir/ordinary.wrapper; fi
    lift_guards "$left" "$right" > "$dir/audit/ParallelGuardSource.lean"
    if cmp -s "$dir/audit/ParallelGuardSource.lean" "$mode/audit/ParallelGuardSource.lean"; then abort 'lost guard mutation'; fi
    guards=$(reject_proof "$dir" ParallelGuardSource ParallelGuards "${guard}_independent" 'Application type mismatch:')

    alter_pair "$worker_before" "$worker_after"
    dir=$control/worker
    analyze "$control/a.c" "$control/b.c" "$folder/worker.c" "$dir"
    lift_dispatch "$dir/ordinary.dispatch" "$emitter" > "$dir/audit/ParallelDispatchSource.lean"
    if cmp -s "$dir/audit/ParallelDispatchSource.lean" "$mode/audit/ParallelDispatchSource.lean"; then abort 'lost dispatcher mutation'; fi
    ranges=$(reject_proof "$dir" ParallelDispatchSource ParallelDispatch worker_matches 'Tactic `rfl` failed:')
    echo "$variant shift, $arity input stream(s). The extractor rejected changes to the tail, stride, base, caller slice bound and dispatcher identity. The lifted guard and worker changes failed at $guards and $ranges."
}
