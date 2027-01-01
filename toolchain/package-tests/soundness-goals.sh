# The goals and definitions of the fixtures of kotowari/06-bootstrap.md
# section 4, as the generator of this repository writes them. The expected
# text is that of the specification's rules, so these are checks of the script.
. "$here/lib-core.sh"
f=$fixtures/soundness
# The obligations and their classes.
list() { core_goals "$1.json" --digests | awk '/^G/ { print $2, $3 }'; }
fixture() { note "$1"; core "$f/$1" "$1.json"; list "$1" | record 'its goals'; }
says() { # NAME ID TEXT
    statement "$1.json" "$2" > said
    if [ "$(cat said)" != "$3" ]; then cat said >&2; echo "$0: $1: $2 has another goal than $3" >&2; exit 1; fi
}
has() { # FILE TEXT
    grep -qF -- "$2" "$1" || { cat "$1" >&2; echo "$0: missing: $2" >&2; exit 1; }
}
# The members of the certificate-like text of the program below a path.
part_of() { flat "$1.json" | grep -F "$2"; }
function_of() { flat "$1.json" | sed -n "s/^\\.fns\\[\\([0-9]*\\)\\]\\.name\\.name \"$2\"\$/\\1/p"; }

# Row 1. The first statement of `lie` is the return that the front end adds.
fixture lie_justifies_unreachable
says lie_justifies_unreachable 'main::lie#s0.postcondition.1' False
must test "$(part_of lie_justifies_unreachable ".fns[$(function_of lie_justifies_unreachable lie)].body[0].kind")" = \
    ".fns[$(function_of lie_justifies_unreachable lie)].body[0].kind.Return.value null"

# Row 7. A binder over nat is not negative.
fixture nat_binder_witnesses
for id in 'main::below_zero#s0.assert.1' 'main::negative_witness#s0.assert.1'; do
    statement nat_binder_witnesses.json "$id" > said
    has said '((0 : Int) ≤ b0_n) ∧'
done

# Row 11. Literals have the type of the subtraction.
fixture int_literal_subtraction
says int_literal_subtraction 'main::zero#s0.assert.1' '((0 : Int) - (1 : Int)) = (0 : Int)'

# Row 12. The coercion of the element and the result of the function.
fixture seq_nat_push_negative
statement seq_nat_push_negative.json 'main::bad#d.refinement.1' > said
case "$(tail -1 said)" in *'(0 : Int) ≤ (-1 : Int)') ;; *) cat said >&2; echo "$0: another coercion" >&2; exit 1 ;; esac
statement seq_nat_push_negative.json 'main::bad#d.refinement.2' > said
has said '(Makoto.Seq.get (Makoto.Seq.push x0_s (-1 : Int)) w0)'

# Row 22. The range of the parameter is the only hypothesis.
fixture requires_own_definedness
must test "$(statement requires_own_definedness.json 'main::f#d.spec_wf.1' | grep -c '^  (h[0-9]* : ')" = 1

# Row 13. The definition carries the fixed termination procedure.
fixture raw_measure_increase
must test "$(list raw_measure_increase)" = 'main::climb#d.termination.1 termination'
core_goals raw_measure_increase.json --definitions > defs
has defs 'decreasing_by makoto_decreasing'

# Rows 14 and 15. One goal for each call in the source, stated without the
# definition, which keeps the call whose value is not used.
for name in self_call_in_unused_let self_call_in_wildcard_scrutinee; do
    fixture $name
    must test "$(list $name | tr '\n' ' ')" = 'main::f#d.termination.1 termination main::f#d.termination.2 termination '
    core_goals $name.json --definitions > defs
    case $name in *_let) bound=b0_unused ;; *) bound=m0 ;; esac
    has defs "let $bound : Int := MakotoPkg.m_main.sf_f x0_n;"
    statement $name.json 'main::f#d.termination.1' > said
    if grep -q 'MakotoPkg\.' said; then echo "$0: the goal names the definition" >&2; exit 1; fi
done

# Row 16. The range of the binder is a hypothesis of the descent, and the
# definition has the body under it.
fixture range_hypothesis_in_quantifier
must test "$(list range_hypothesis_in_quantifier)" = 'main::any#d.termination.1 termination'
statement range_hypothesis_in_quantifier.json 'main::any#d.termination.1' > said
has said '((0 : Int) ≤ b0_i) ∧ (b0_i < x0_n)'
core_goals range_hypothesis_in_quantifier.json --definitions > defs
has defs 'let m0 : Int := (0 : Int)'
has defs 'if c'

# Row 18. A loop whose head always returns, with an empty body in the source:
# the program has an empty body and the condition false, and there is no goal
# after the head.
fixture loop_head_always_returns_empty
first=$(function_of loop_head_always_returns_empty first)
flat loop_head_always_returns_empty.json | sed -n "s/^\\.fns\\[$first\\]\\.body\\[[0-9]*\\]\\.kind\\.While\\.//p" > loop
must test "$(grep -c '^cond' loop)" = 1
must grep -qx 'cond.Const.Bool false' loop
must grep -qx 'body \[\]' loop
must grep -q '^head\[0\]' loop
must test "$(list loop_head_always_returns_empty | sed -n 's/^main::first#[^ ]* //p' | tr '\n' ' ')" = 'invariant_entry postcondition '

# Row 19. One goal of the declaration for the result.
fixture spec_id_result_refinement
must test "$(list spec_id_result_refinement)" = 'main::id#d.refinement.1 refinement'
# Row 20. No goal, and the intrinsics are in the program.
fixture empty_main_no_capabilities
must test -z "$(list empty_main_no_capabilities)"
must test -n "$(flat empty_main_no_capabilities.json | grep '^\.fns\[[0-9]*\]\.intrinsic "')"
# Row 21.
fixture join_excludes_returning_arm
must test "$(list join_excludes_returning_arm)" = 'main::early#s2.assert.1 assert'

# Row 24. Each of the 256 arms is tested in order, and the default of the
# carrier is after the last.
fixture byte_match_fallback
must test -z "$(list byte_match_fallback)"
core_goals byte_match_fallback.json --definitions | awk '/sf_byte/ { on = 1 } on' > defs
must test "$(grep -o 'x0_x = ([0-9]* : Int)' defs | sed 's/x0_x = (//; s/ .*//' | tr '\n' ' ')" = "$(awk 'BEGIN { for (i = 0; i < 256; i++) printf "%d ", i }')"
has defs 'else (0 : Int)'
must test "$(tr '\n' ' ' < defs | sed 's/.*x0_x = (255 : Int)//' | grep -c 'else (0 : Int)')" = 1
note 'the goals and definitions are those of the specification'
