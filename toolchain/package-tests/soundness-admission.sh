# Definitions that Lean does not admit, because the fixed termination
# procedure finds no decrease: rows 13, 14 and 15 of the table in
# kotowari/06-bootstrap.md section 4. `prove` and a release report the same
# reason, the item and its line, and try no goal. The goal of the call that
# does not descend is false.
. "$here/lib-lean.sh"
. "$here/lib-soundness.sh"
export ELAN_HOME="$elan" KAMOTSU_JOBS=1
rejected() { # NAME ID VALUE ...
    name=$1 id=$2
    shift 2
    fixture "$name"
    json --package "$name" check
    brief
    json --package "$name" prove
    grep '"code":"W0003"' "$log/$step.out" > reason
    must test "$(grep -c . reason)" = 1
    brief
    json --package "$name" build --release --unreviewed
    grep '"code":"W0003"' "$log/$step.out" | must cmp - reason
    brief
    unpublished "$name"
    refute_at "$name" "$id" "$@"
}
rejected raw_measure_increase 'main::climb#d.termination.1' -2 1
rejected self_call_in_unused_let 'main::f#d.termination.1' 1
rejected self_call_in_wildcard_scrutinee 'main::f#d.termination.1' 1
