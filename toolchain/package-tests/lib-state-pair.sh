# Comparisons in Lean of two public functions that share private helpers.
# shellcheck shell=sh
# shellcheck disable=SC2154
. "$here/lib-state.sh"
with_lean
# The contract says little, and so finds none of the changes: every function
# has to have one, with an example that it admits and one that it forbids.
promise='result == 0' admitted=0 forbidden=1
pair() { # HELPERS PARAMETERS EXAMPLE RESULT BODY OTHER_BODY
    rm -rf source proof
    step_package source
    printf '%s\n' "$1" > source/src/step.mkt
    for made in exact preview; do
        body=$5
        [ $made = exact ] || body=$6
        {
            echo "pub fn $made($2) -> $4 ensures $promise;"
            echo "example $made($3) == $admitted;"
            echo "example $made($3) != $forbidden;"
        } >> source/src/step.spec.mkt
        printf 'pub fn %s(%s) -> %s { %s }\n' $made "$2" "$4" "$body" >> source/src/step.mkt
    done
}
# Compare, and keep what the report says of the equivalence.
same() {
    learn source --compare all lean-full-state ../proof
    proved
    flat proof/learn.json | grep '^\.equivalence\.' > report
    must grep -qxF '.equivalence.status "proved"' report
    grep -E '^\.equivalence\.(alignment|input_coordinates|lean_loops|mutable_parameters|opaque_helpers|status)' report | record 'the equivalence'
    theorem=$(sed -n 's/^\.equivalence\.lean\.source_digest "\(.*\)"$/\1/p' report)
    must test ${#theorem} = 71
}
different() {
    learn source --compare all lean-full-state ../proof
    refuses
    must test ! -e proof
}
