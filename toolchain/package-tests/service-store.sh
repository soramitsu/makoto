# The key-value store of examples/0.2, function by function: its goals are
# proved, and with one operation, lemma or assertion changed exactly the
# stated one stays open.
. "$here/lib-package.sh"
store() { example kvstore; changing=src/kvstore.mkt; }
items() { for one do item kvstore "$one"; done; }
store
items kvstore::push_byte kvstore::copy_bytes kvstore::same_bytes kvstore::push_node
change 'push_byte(&mut v, b[i])?' 'push_byte(&mut v, 0u8)?'
items kvstore::copy_bytes
store
change '(*node).rest = rest;' '(*node).rest = None;'
items kvstore::push_node
store
note 'The empty table and a lookup'
items collections::valid_zero collections::include_zero collections::valid_empty_buckets \
    'collections::collections::HashMap<string::String,Vec<u8>>::new' \
    main::inserted_lookup main::known_lookup main::put_then_get_returns_the_value
changing=src/main.mkt
change 'v@ == [118]' 'v@ == [119]'
items main::put_then_get_returns_the_value
store
note 'The lookup that the history keeps'
items kvstore::copied_value kvstore::copied_lookup kvstore::pushed_lookup
changing=src/kvstore.proof.mkt
change 'ensures match history {
        Some(n) => n.key@ == k && n.rest == before.undo' 'ensures match history {
        Some(n) => n.key@ != k && n.rest == before.undo'
items kvstore::pushed_lookup
store
note 'Undo gives back the lookup'
undo=main::undo_restores_the_previous_view
items main::inserted_lookup main::unchanged_lookup main::previous_lookup kvstore::restored_entry kvstore::same_entry \
    kvstore::recorded_entry kvstore::undo_restores_lookup $undo
changing=src/main.mkt
right='assert match first {
                        Ok(_) => view(s).get(b"k") == Some(b"1"@),
                        Err(_) => !view(s).contains_key(b"k"),
                    };'
for wrong in "$(printf '%s' "$right" | sed 's/b"1"/b"2"/')" "$(printf '%s' "$right" | sed 's/!view/view/')"; do
    change "$right" "$wrong"
    items $undo
    change "$wrong" "$right"
done
store
note 'The origin of the history'
items kvstore::replay_one kvstore::rollback_insert kvstore::rollback_delete kvstore::pushed_origin kvstore::inserted_origin \
    kvstore::failed_put kvstore::successful_put kvstore::delete_result kvstore::kept_origin kvstore::popped_origin
for one in kvstore::put kvstore::delete kvstore::undo; do
    json --package kvstore prove --native-proofs --item $one
    brief every
done
change 'assert s.undo == old(s).undo;' 'assert s.undo != old(s).undo;'
items kvstore::undo
cite kvstore
store
note 'A push without a reservation'
change '    let reserved = vec_try_reserve(&mut v, 1);
    if !reserved {
        return Err(AllocError);
    }
' ''
json --package kvstore prove --native-proofs --item kvstore::push_byte
brief every
open_goals kvstore
