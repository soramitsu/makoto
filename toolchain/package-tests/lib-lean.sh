# Lean: the parts that need the pinned 4.30.0, and proofs that a goal is false.
. "$here/lib-core.sh"
sysroot=$elan/toolchains/leanprover--lean4---v4.30.0
[ -x "$sysroot/bin/lean" ] || skip 'because the pinned Lean 4.30.0 is not installed'
# The tool sees it only where a part says so.
lean_tool() { ELAN_HOME=$elan "$@"; }
library=$keep/lean
# The options of the generated modules (crates/ukehi, emit.rs).
lean() { # DIRECTORY ARGUMENT ...
    (cd "$1" && shift && LEAN_PATH="$sysroot/lib/lean:$library:." "$sysroot/bin/lean" -j1 \
        -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096 "$@")
}
make_kept lean sh -c '
    rm -rf "$1.new"
    mkdir "$1.new"
    cp -R formal/lean/Makoto "$1.new/"
    cd "$1.new"
    for name in Prelude Proof/Termination Proof/SeqSimp Proof/WordSimp Proof/Seq Proof/Word Proof/Auto; do
        LEAN_PATH="$2/lib/lean:." "$2/bin/lean" -j1 -o "Makoto/$name.olean" "Makoto/$name.lean" || exit 1
    done
    mv "$1.new" "$1"' - "$library" "$sysroot"

# Write the generated modules of a program to DIRECTORY/MakotoPkg.
modules() { # CORE DIRECTORY
    mkdir -p "$2/MakotoPkg"
    core_goals "$1" --definitions > "$2/MakotoPkg/Defs.lean"
    core_goals "$1" --goals > "$2/MakotoPkg/Goals.lean"
}
# Lean accepts one of them without a word.
elaborates() { # DIRECTORY MODULE
    lean "$1" -R . -o "MakotoPkg/$2.olean" "MakotoPkg/$2.lean" > "$log/lean" 2>&1 && [ ! -s "$log/lean" ]
}
# Check with Lean that the goal of an obligation is false, so that no evidence
# for it can exist. The script proves the negation of the goal. It uses no
# axiom but the three of Lean. A goal of a program whose definitions Lean does
# not admit is stated alone, and must not name them.
refute() { # PACKAGE ID SCRIPT
    rm -rf refutation
    mkdir refutation
    core "$1" refutation/core.json
    modules refutation/core.json refutation
    goal=$(goal_name refutation/core.json "$2")
    statement refutation/core.json "$2" > refutation/statement
    must test -s refutation/statement
    if elaborates refutation Defs; then
        elaborates refutation Goals || { cat "$log/lean" >&2; echo "$0: $1: Lean refuses the goals" >&2; exit 1; }
        header='import MakotoPkg.Goals' goal=MakotoPkg.Goals.$goal
    else
        if grep -q 'MakotoPkg\.' refutation/statement; then echo "$0: $2 names definitions that are not admitted" >&2; exit 1; fi
        header=$(printf 'import Makoto.Prelude\n\ndef soundnessGoal : Prop :=\n'; sed 's/^/  /' refutation/statement) goal=soundnessGoal
    fi
    {
        echo "$header"
        cat "$here/refute.lean"
        printf 'theorem soundness_refutation : ¬ %s := by\n  unfold %s\n' "$goal" "$goal"
        printf '%s\n' "$3" | sed 's/^/  /'
        printf '\n#print axioms soundness_refutation\n'
    } > refutation/Refute.lean
    lean refutation Refute.lean > "$log/lean" 2>&1 || { cat "$log/lean" refutation/Refute.lean >&2; echo "$0: $2 is not refuted" >&2; exit 1; }
    if grep -Eq 'error|sorry' "$log/lean"; then cat "$log/lean" >&2; exit 1; fi
    axioms=$(tr '\n' ' ' < "$log/lean" | sed -n "s/.*'soundness_refutation' depends on axioms: \\[\\(.*\\)\\].*/\\1/p")
    if [ -z "$axioms" ]; then must grep -q "'soundness_refutation' does not depend on any axioms" "$log/lean"; fi
    for axiom in $(echo "$axioms" | tr ',' ' '); do
        case $axiom in propext|Quot.sound|Classical.choice) ;; *) echo "$0: $2: the refutation uses $axiom" >&2; exit 1 ;; esac
    done
    note "Lean proves that $2 is false"
}
# The same with values for the variables of the goal in their order. Every
# hypothesis has to hold for them, and the claim must not.
refute_at() { # PACKAGE ID VALUE ...
    package_=$1 id=$2
    shift 2
    core "$package_" values.json
    statement values.json "$id" > values
    # The variables are on the first line, and each hypothesis has its own.
    count=$(sed -n '1s/^∀ \(.*\),$/\1/p' values | grep -o ' : ' | wc -l)
    must test "$count" -eq $#
    script='intro h
have hc := h'
    for value do script="$script ($value)"; done
    for _ in $(grep -E '^  \(h[0-9]+ : ' values | sed 's/ .*//; s/.*/x/'); do script="$script (by fact)"; done
    refute "$package_" "$id" "$script
revert hc
absurd"
}
