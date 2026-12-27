# Every edit is unique in its original translation unit. A different
# refusal (or simply failing to compile the probe) does not satisfy a test.
scalar_reject() {
    edit "$code" "$1" "$2" > "$folder/scalar-control.c"
    refuse "$3" scalar "$folder/scalar-control.c" "$arity" "$runtime" "$checked" 0
}

scalar_controls() {
    local code checked decl helper block call status fault message
    decl="MK_UNUSED_LOCAL uint8_t v$((5+runtime));"
    for checked in 1 0; do
        if ((checked)); then code=$folder/ordinary.c; else code=$folder/release.c; fi
        scalar_reject "$decl" "${decl/uint8_t/uint64_t}" 'scalar local type'
        scalar_reject "$decl" "${decl%;}, v99;" 'scalar local type'
        scalar_reject 'if (!is_signed) return x >> k;' 'if (!is_signed) return x << k;' 'unrecognized integer helper mk_i_shr'
    done
    helper=$("$driver" region "$folder/ordinary.c" 'static _Noreturn void mk_checked_fault(' $'\n}')
    scalar_reject 'static inline uint64_t mk_i_mask(' "$helper"$'\nstatic inline uint64_t mk_i_mask(' 'unexpected scalar fault helper'
    checked=1 code=$folder/ordinary.c
    scalar_reject "$helper" "${helper/exit(status);/exit(0);}" 'unexpected scalar fault helper'
    scalar_reject "$helper" "${helper/length, stderr/length, stdout}" 'unexpected scalar fault helper'
    for status in 101 102 104; do
        block=$(grep -m1 -B1 -A1 "mk_checked_fault(.*\, $status);" "$code")
        call=$(sed -n '2p' <<< "$block")
        scalar_reject "$call" "${call%, *}, 0);" 'wrong fault length or status'
        if [[ $status == 101 ]]; then
            message=$(sed 's/", [0-9][0-9]*,/", 1,/' <<< "$call")
            scalar_reject "$call" "$message" 'wrong fault length or status'
            fault=$(sed 's/\\163\\064\\056/\\163\\065\\056/' <<< "$call")
            scalar_reject "$call" "$fault" 'wrong fault site or class'
        elif [[ $status == 104 ]]; then
            scalar_reject "$block"$'\n' '' 'missing scalar shift check'
        fi
    done
}
compiled_fault() {
    local expected=$1 status=0
    shift
    "$driver" scalar "$folder/ordinary.c" "$arity" "$runtime" 1 "$expected" > "$folder/wanted"
    "$folder/fallback-ordinary-original" "$@" > "$folder/out" 2> "$folder/err" || status=$?
    [[ $status == "$expected" && ! -s $folder/out && -s $folder/wanted ]] || abort "missing compiled fault $expected"
    cmp "$folder/err" "$folder/wanted"
}
fallback() {
    local emission checked code store readword first second call which probe changed inputs mask values passed
    scalar_controls
    call='UINT64_C(5)'
    if [[ $arity == 2 ]]; then call='&keys'; fi
    if ((runtime)); then call+=', argc == 3 ? 64U : 32U'; fi
    for emission in ordinary release; do
        if [[ $emission == ordinary ]]; then checked=1; else checked=0; fi
        code=$folder/$emission.c
        store=$(grep -E '^        \(\*v0\)\.data\[v[0-9]+\] = v[0-9]+;$' "$code")
        readword=$(sed -nE 's/^        (v[0-9]+) = \(\*v1\)\.data\[v[0-9]+\];$/\1/p' "$code")
        edit "$code" "$store" "${store% = *} = $readword;" > "$folder/$emission-altered.c"
        "$driver" stores "$code" "$runtime" > "$folder/expected"
        read -r first second < "$folder/expected"
        for which in original changed; do
            if [[ $which == changed ]]; then first=3 second=3 code=$folder/$emission-altered.c; fi
            "$driver" scalar "$code" "$arity" "$runtime" "$checked" 0 > "$folder/$emission.$which"
            probe=$folder/fallback-$emission-$which
            {
                echo '#define main compiler_entry'
                cat "$code"
                echo '#undef main'
                "$driver" render "$here/templates/Fallback.c.in" "caller=$caller" "capture=$call" "first=$first" "second=$second"
            } > "$probe.c"
            cc -std=c11 -O1 "$probe.c" -o "$probe"
            "$probe"
        done
    done
    compiled_fault 101 short
    if ((runtime)); then compiled_fault 104 bad shift; fi
    cmp "$folder"/{ordinary,release}.original
    cmp "$folder"/{ordinary,release}.changed
    values=' 5' inputs='(fun _ => 3)'
    if [[ $arity == 2 ]]; then values='' inputs='(fun k => if k.val = 0 then 3 else 5)'; fi
    if ((runtime)); then values+=' 32'; fi
    passed="GuardAudit.Source.$guard count d addresses"
    changed="def changedFallbackValue$capture (xs : Fin $arity → Word) : Word :="$'\n'"$(cat "$folder/ordinary.changed")"
    echo "def fallbackValue$capture (xs : Fin $arity → Word) : Word :="
    cat "$folder/ordinary.original"
    render Fallback "capture=$capture" "args=$args" "arity=$arity" "grain=$grain" \
        "passed=$passed" "selected=(0 : Word) < count ∧ (∀ k, count ≤ lengths k) ∧ $passed" \
        "scalar=runCallerScalar checked dst src (fallbackValue$args) lengths count" \
        "bad_value=$changed" "inputs=$inputs" "values=$values"
}
