# Programs with a goal that must stay open, and next to them the program
# without the fault, whose goals are all proved (kotowari/09 section 4). The
# release of a program with an open goal is refused with K0301.
. "$here/lib.sh"
main=src/main.mkt
start() { copy "$fixtures/services/$1" "$1"; pkg=$1; note "$1"; }

start s2_02_two_element_loans
marked $pkg disjoint
open_goals $pkg
change '    requires i < v.len() && j < v.len()
' '    requires i < v.len() && j < v.len() && i != j
'
accepted $pkg

start s2_03_splice_replaces_window
marked $pkg assert
open_goals $pkg
change '    assert a[1] == 6; // <- assert' '    assert a[3] == 8;'
accepted $pkg
change '    assert a[3] == 8;' '    assert a[2] == 7;'
accepted $pkg

start s2_05_break_keeps_condition
marked $pkg assert
open_goals $pkg
change '    assert i == 10; // <- assert' '    assert i <= 10;'
accepted $pkg

start s2_06_continue_owes_invariant
marked $pkg invariant_preserved
open_goals $pkg
change '        i = i + 1;
        if i == 5 {' '        total = total + 2;
        i = i + 1;
        if i == 5 {'
change '        }
        total = total + 2;
    }' '        }
    }'
accepted $pkg

start s2_07_impl_requires_stronger
marked $pkg impl_contract
open_goals $pkg
change '        requires scale <= 10 // <- impl_contract' '        requires scale <= 1000'
accepted $pkg

for case in s2_08_closure_requires_weaker_type:precondition s2_09_invariant_broken_then_restored:refinement \
    s2_13b_lock_body_breaks_invariant:refinement s2_16_recv_fills_nothing:assert s2_18a_env_read_twice:assert; do
    start ${case%:*}
    marked $pkg ${case##*:}
    open_goals $pkg
done

start s2_10_index_after_unchecked_push
marked $pkg bounds
open_goals $pkg
change '    let x: u64 = v[0]; // <- bounds' '    match pushed {
        Ok(_) => {
            let x: u64 = v[0];
        }
        Err(_) => {}
    }'
accepted $pkg

start s2_17_u128_product
marked $pkg overflow
open_goals $pkg
change '    a * b // <- overflow' '    a *% b'
accepted $pkg
