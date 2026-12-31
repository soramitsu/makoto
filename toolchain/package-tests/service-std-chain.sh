# The collision chains of std::collections: each function is proved as it is,
# and with one operation or premise changed exactly the stated guarantee
# stays open.
. "$here/lib.sh"
# Reading a file a second time finds the evidence of the first.
export KAMOTSU_EVIDENCE_CACHE="$work/evidence"
start() { # ITEM FILE
    item=$1 changing=src/$2 pkg=chain
    rm -rf chain
    copy "$root/std/collections" chain
    chmod -R u+w chain
    item chain "$item"
}
broken() { # TEXT NEW_TEXT
    change "$1" "$2"
    item chain "$item"
    cite chain
}
start collections::append_entry collections.mkt
broken 'let room = vec_try_reserve(&mut chain, 1);' 'let room = true;'
note 'A failure that is reported after a push that succeeded'
start collections::append_selected collections.mkt
broken 'return true;' 'return false;'
note 'A key that is already in the chain'
start collections::pushed_chain collections.proof.mkt
broken 'requires !include_entries(a, a.len(), Map::empty()).contains_key(e.0@)' 'requires true'
note 'A replacement stores the given bytes'
start collections::set_value collections.mkt
broken 'let previous = mem_replace(&mut entry.1, value);' 'let empty: Vec<u8> = vec_new();
    let previous = mem_replace(&mut entry.1, empty);'
note 'A removal takes the selected entry'
start collections::erase_selected collections.mkt
broken 'vec_remove(&mut chain, i)' 'vec_remove(&mut chain, 0)'
note 'A lookup finds the key and copies the value'
lookup='collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone'
start "$lookup" collections.mkt
json --package chain prove --native-proofs --item "$lookup"
brief every
broken 'Ok(Some(copy))' 'Ok(None)'
start "$lookup" collections.mkt
broken 'vec_extend_from_slice(&mut copy, &self.buckets[b][i].1);' ''
note 'Examples with two keys in one bucket'
start collections::@example4 collections.spec.mkt
broken 'from_bytes([69])) != Ok(Some([1]));' 'from_bytes([69])) == Ok(Some([1]));'
start collections::@example7 collections.spec.mkt
broken ') != Ok(Some([2]));' ') == Ok(Some([2]));'
