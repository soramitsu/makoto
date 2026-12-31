# The comparison in Lean is only for all inputs and needs the pinned Lean. A
# mode that does not fit is refused before Lean is looked for.
. "$here/lib-state.sh"
export ELAN_HOME="$absent"
loops source 'touch(&mut state, j);'
learn source --compare all lean-full-state ../proof
without_lean
refuses
note 'an observed result, and only the inputs that succeed'
learn source --compare all lean-full-state ../proof --observe 2
refuses
learn source --compare all-success lean-full-state ../proof
refuses
must test ! -e proof
note 'With native timing'
switches native
for action in --compare --synthesize; do
    # The words of $native have no blanks.
    # shellcheck disable=SC2086
    learn native $action all lean-full-state ../rejected $native
    without_lean
    refuses
    # shellcheck disable=SC2086
    for other in 'all-success lean-full-state' 'all return-value'; do
        learn native $action $other ../rejected $native
        if grep -q W0001 said; then echo "$0: Lean was looked for" >&2; exit 1; fi
        refuses
    done
done
must test ! -e rejected
