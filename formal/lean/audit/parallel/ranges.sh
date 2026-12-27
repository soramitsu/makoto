# Compile the extracted callbacks, two wrappers and the reverse-order
# dispatcher. Only C writes the observation stream. Makoto checks all words.
guard_before='d - s0 : s0 - d) < count * sizeof(uint64_t)'
guard_after='d - s0 : s0 - d) < count'
worker_before='quotient + (chunk < remainder)'
worker_after='quotient - (chunk < remainder)'
tail_before='i < count; ++i'
tail_after='count - i > 1; ++i'
stride_before='count - i >= 8; i += 8'
stride_after='count - i >= 8; i += 7'
base_before='uint64_t *dst = (uint64_t *)out + first;'
base_after='uint64_t *dst = (uint64_t *)out;'

range_probe() {
    local label callback=$folder/ordinary.callback wrapper=$folder/ordinary.wrapper
    mkdir -p "$folder/dispatch"
    cp "$here/probe/dispatch.h" "$folder/dispatch/"
    cp "$callback" "$folder/original"
    edit "$callback" "$tail_before" "$tail_after" > "$folder/short_tail"
    edit "$callback" "$stride_before" "$stride_after" > "$folder/short_stride"
    edit "$callback" "$base_before" "$base_after" > "$folder/wrong_base"
    edit "$dispatcher" "$worker_before" "$worker_after" > "$folder/worker.c"
    edit "$wrapper" "$guard_before" "$guard_after" > "$folder/guard.c"
    {
        echo '#include <stdint.h>'
        echo '#include <stddef.h>'
        echo 'static int mk_interleave64;'
        cat "$callback"
        echo
        for label in short_tail short_stride wrong_base; do
            edit "$folder/$label" "${name}_chunk" "$label"
            echo
        done
        cat "$dispatcher"
        "$driver" replace "$folder/worker.c" 0 mk_parallel_ mutant_parallel_ > "$folder/renamed"
        "$driver" replace "$folder/renamed" 0 mk_range_fn mutant_range_fn
        cat "$wrapper"
        echo
        edit "$folder/guard.c" "int $name(" 'int wrong_guard('
        echo
        edit "$wrapper" "int $name(" 'int wrong_range(' > "$folder/renamed"
        edit "$folder/renamed" 'mk_parallel_apply(' 'mutant_parallel_apply('
        echo
        cat "$here/probe/ranges.inc"
    } > "$folder/range_callbacks.c"
    cc -std=c11 -O2 -Wall -Wextra -Werror -D__APPLE__=1 -I "$folder" \
        -DPAIR="$((arity-1))" -DRUNTIME="$runtime" -DGRAIN="$grain" \
        -DORIGINAL="${name}_chunk" -DWRAPPER="$name" "$folder/range_callbacks.c" -o "$folder/ranges"
    "$folder/ranges" > "$folder/ranges.bin"
    "$driver" observe "$folder/ranges.bin" "$arity" "$runtime" "$grain" > "$folder/observations"
    echo "$variant shift, $arity input stream(s): $((34*(arity+1)*(1+2*runtime))) emitted callback ranges and the $((4*grain+1))-word reverse dispatch matched the scalar result. Tail, stride, base, guard and worker mutations changed the expected words."
}

difference() {
    local expected observed condition candidate=$1 proof='' addresses
    read -r expected observed
    if [[ $1 == wrong_guard ]]; then
        if [[ $arity == 1 ]]; then addresses='(fun _ => 4096)'; else addresses='(fun k => if k.val = 0 then 4096 else 4480)'; fi
        condition="¬ beforeGuard 8 4104 $addresses ∧ afterGuard 8 4104 $addresses"
        candidate=original
        proof=$'unfold beforeGuard afterGuard\n  '
    else
        condition="result original $2 $3 $4 $5 $6 = some $expected"
    fi
    render Difference "name=$1" "condition=$condition" "seq=sequential $2 $3 48 $4 $5 $6" \
        "expected=$expected" "candidate=$candidate" "args=$2 $3 $4 $5 $6" "observed=$observed" "proof=$proof"
}
control_witnesses() {
    local maskparam=_mask keyparam=_key key='(2611923443488327891 : Word)' mask='(2611923443488327891 : Word)' shift=
    local label actual expected observed module
    if [[ $arity == 2 ]]; then maskparam=mask keyparam=key mask=mask key='(fun j => mem (key + start + j))'; fi
    if ((runtime)); then shift=' 32'; fi
    echo 'import Stores'
    for module in GoodDispatch BadDispatch; do
        if [[ $module == GoodDispatch ]]; then actual=$dispatcher; else actual=$folder/worker.c; fi
        lift_dispatch "$actual" "$emitter" > "$folder/dispatch.lean"
        sed -e '1,/^import Std$/d' -e "s/Makoto.NativeLoops.DispatchAudit.Source/ControlWitnesses.$module/g" "$folder/dispatch.lean"
    done
    for label in original short_tail short_stride wrong_base; do
        printf 'def %s : Plan := ' "$label"
        "$driver" plan "$folder/$label"
        echo
    done > "$folder/plans"
    "$driver" guard "$folder/ordinary.wrapper" "$arity" beforeGuard > "$folder/guards"
    "$driver" guard "$folder/guard.c" "$arity" afterGuard >> "$folder/guards"
    render Control "mask=$mask" "key=$key" "key_param=$keyparam" "mask_param=$maskparam" "shift=$shift" \
        'seed=2611923443488327891' 'multiplier=11400714819323198485' 'span=24' 'twice=48' \
        "plans=$(cat "$folder/plans")" "guards=$(cat "$folder/guards")"
    {
        difference short_tail 0 24 3 9 11
        difference short_stride 0 0 3 8 10
        difference wrong_base 0 24 3 9 0
        difference wrong_guard 1 0 0 8 2
        read -r expected observed
        render Worker "expected=$expected" "observed=$observed" "total=$((4*grain+1))" "grain=$grain"
    } < "$folder/observations"
}
