# The lemmas about a fold over a linked list of changes to a map, each with
# evidence of its own kind, and the same with another key or without the
# premise that a key is absent.
. "$here/lib-linked.sh"
released_history map "$fixtures/linked_map.mkt"
zero_weights map 'history::step#d.lemma.1' makoto-linear/4-fold-step/1 direct
zero_weights map 'history::rollback_insert#d.lemma.1' makoto-linear/4-map-cancel/1 direct
zero_weights map 'history::rollback_delete#d.lemma.1' makoto-linear/4-map-cancel/1 direct
note 'Another key'
cp "$fixtures/linked_map.mkt" changed
once changed '== fold(apply(m, n.key' '== fold(apply(m, n.other'
stays_open key changed
note 'The key may be there'
cp "$fixtures/linked_map.mkt" changed
# The premise is in two lemmas. The first is the one of the insertion.
awk '!done && sub(/None => !m\.contains_key\(k\)/, "None => true") { done = 1 } { print }' "$fixtures/linked_map.mkt" > changed
must test "$(diff "$fixtures/linked_map.mkt" changed | grep -c '^>')" = 1
stays_open premise changed
