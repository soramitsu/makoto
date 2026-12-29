#!/bin/sh
# Independent Lean invocations keep identically named generated declarations
# and the ten MakotoEvidence.ev theorems in disjoint environments.
set -eu
scratch=$(mktemp -d "$work/package.XXXXXXXX")
export LEAN_PATH="$scratch:$LEAN_PATH"
pkg="$scratch/MakotoPkg"
mkdir -p "$pkg"
generated="$tests/generated"
quiet() {
    if ! lean -j1 "$@" > "$scratch/log" 2>&1 || [ -s "$scratch/log" ]; then
        echo "Expected clean elaboration: lean $*" >&2
        cat "$scratch/log" >&2
        exit 1
    fi
}
audit() {
    sed "s/TEST_MODULE/$1/g;s/BASE_MODULE/$2/g" "$tests/audit.lean.in" > "$scratch/Audit.lean"
    lean -j1 -DwarningAsError=true "$scratch/Audit.lean"
}
check_source() {
    if ! "$producer" "$@"; then echo "$2 differs from A1" >&2; exit 1; fi
}
compile() {
    quiet $fixed --root "$1" -o "$pkg/$2.olean" "$1/MakotoPkg/$2.lean"
}
script() {
    printf '%s\n' "$2" > "$scratch/script"
    "$producer" 2 "$1" "$scratch/script" > "$scratch/Wrapper$index.lean"
    quiet --root "$scratch" -o "$scratch/Wrapper$index.olean" "$scratch/Wrapper$index.lean"
    audit "Wrapper$index" MakotoPkg.Goals
    index=$((index+1))
}
case $1 in
    empty)
        "$producer" 1 0 > "$pkg/Defs.lean"
        "$producer" 1 1 > "$pkg/Goals.lean"
        check_source 6 "$pkg/Defs.lean" 0
        check_source 6 "$pkg/Goals.lean" 1
        compile "$scratch" Defs
        compile "$scratch" Goals
        echo "Empty Defs and Goals elaborated with the A1 §1 separator."
        ;;
    generated)
        check_source 3 "$generated/MakotoPkg/Defs.lean" 0 "$appendix"
        check_source 3 "$generated/MakotoPkg/Goals.lean" 1 "$appendix"
        compile "$generated" Defs
        compile "$generated" Goals
        for module in Descent Unfolding; do
            quiet --root "$generated" -o "$scratch/$module.olean" "$generated/$module.lean"
            audit "$module" MakotoPkg.Goals
        done
        index=1
        script 1 ukehi_arith
        for goal in 2 3 4 5 6; do script "$goal" ukehi_auto; done
        script 7 ukehi_bits
        script 7 ukehi_compute
        script 8 'ukehi_unfold [MakotoPkg.m_geo.sf_origin]'
        script 3 'intro x0_a x0_i t0_0 t1_0 t2_0 t3_0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
intro
simpa only [h7] using h10'
        ;;
    exhaustive)
        "$producer" 5 > "$pkg/Defs.lean"
        compile "$scratch" Defs
        cat > "$scratch/MatchProbe.lean" <<'END'
import MakotoPkg.Defs
example : MakotoPkg.m_match.sf_byte (-1 : Int) = (0 : Int) := by decide +kernel
example : MakotoPkg.m_match.sf_byte (0 : Int) = (1 : Int) := by decide +kernel
example : MakotoPkg.m_match.sf_byte (255 : Int) = (256 : Int) := by decide +kernel
example : MakotoPkg.m_match.sf_byte (256 : Int) = (0 : Int) := by decide +kernel
END
        quiet $fixed "$scratch/MatchProbe.lean"
        echo "Exhaustive u8 match and raw fallback verified under fixed options."
        ;;
    TerminationRejected*)
        source=tests/$1.lean.in
        check_source 6 "$source" 0
        expected='makoto_decreasing could not establish a raw source decrease'
        detail=$expected
        if [ "$1" != TerminationRejected ]; then detail='⊢ 0 ≤ x0_n ∧ x0_n < x0_n'; fi
        log="$scratch/log"
        if lean -j1 $fixed "$source" > "$log" 2>&1 ||
            ! grep -Fq "$expected" "$log" || ! grep -Fq "$detail" "$log" ||
            grep -Fq 'warning:' "$log" || [ "$(grep -Fo 'error:' "$log" | wc -l)" -ne 1 ]; then
            echo "Expected exactly one rejection for $source: $detail" >&2
            cat "$log" >&2
            exit 1
        fi
        echo "$source: $detail"
        ;;
    tests/*.lean)
        check_source 4 "$1"
        module=$(printf '%s' "${1%.lean}" | tr '/' '.')
        out="$scratch/${1%.lean}.olean"
        mkdir -p "$(dirname "$out")"
        quiet $fixed -o "$out" "$1"
        audit "$module" Makoto.Proof.Termination
        ;;
    *) exit 2 ;;
esac
