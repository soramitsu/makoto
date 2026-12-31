# As service-open.sh, for the rest of the programs.
. "$here/lib.sh"
main=src/main.mkt
start() { copy "$fixtures/services/$1" "$1"; pkg=$1; note "$1"; }

for case in s2_23_atomic_store_outside_refinement:refinement s2_24_mutex_fact_after_lock:assert \
    s2_32b_random_not_deterministic:assert s2_35_atomic_fact_after_access:assert \
    s2_38a_instance_specific_goals:overflow s2_39_dispatch_arm_per_function:postcondition; do
    start ${case%:*}
    marked $pkg ${case##*:}
    open_goals $pkg
done
for name in s2_34_u128_edges s2_37_range_disjointness_cases; do
    start $name
    note "$(grep -n '// <- ' $pkg/$main | tr '\n' ' ')"
    open_goals $pkg
done

start s2_28_recv_window
marked $pkg assert
open_goals $pkg
change '    assert out[11] == 9; // <- assert' '    assert out[2] == 9;'
accepted $pkg
change '    assert out[2] == 9;' '    assert out[3] == 9;'
accepted $pkg
change '    assert out[3] == 9;' '    assert out[12] == 9;'
accepted $pkg
change '    assert out[12] == 9;' '    assert out[4] == 9;'
open_goals $pkg
change '    assert out[4] == 9;' '    if r >= 0 && r < 8 {
        assert out[11] == 9;
    }'
open_goals $pkg

start s2_32a_x25519_deterministic
note "$(grep -n 'assert a == b;' $pkg/$main)"
accepted $pkg
json --package $pkg prove
brief every
change 'let mut b: [u8; 32] = [0u8; 32]' 'let mut b: [u8; 32] = [9u8; 32]'
accepted $pkg
change 'assert a == b;' 'assert a == sk;'
open_goals $pkg
change 'assert a == sk;' 'assert a == b;'
change 'if r1 >= 0 && r2 >= 0' 'if r1 >= 0'
open_goals $pkg

start s2_33_subslice_window_bounds
marked $pkg assert
open_goals $pkg
change '    assert a[2] == 7; // <- assert' '    assert a[1] == 6;'
open_goals $pkg
change '    assert a[1] == 6;' '    assert a[0] == 5;'
accepted $pkg
change '    assert a[0] == 5;' '    assert a[3] == 8;'
accepted $pkg
