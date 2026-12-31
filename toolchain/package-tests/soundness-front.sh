# Fixtures of kotowari/06-bootstrap.md section 4 that the front end refuses:
# `check` has exactly one error, and a release stops there. Rows 3, 4, 8, 17
# and 18 of the table.
. "$here/lib.sh"
. "$here/lib-soundness.sh"
for name in loan_mutated_in_argument two_exclusive_loans write_through_shared_reference shared_reference_lent_mutably \
    refined_place_lent_as_base whole_slice_assignment unused_refined_empty_constant negative_example_word_out_of_range loop_head_always_returns
do
    fixture $name
    json --package $name check
    must test "$(grep -c '"severity":"error"' "$log/$step.out")" = 1
    refused $name
done
fixture loop_head_always_returns_empty
json --package loop_head_always_returns_empty check
brief
