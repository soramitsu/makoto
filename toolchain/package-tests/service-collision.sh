# A hash map whose keys A, E and I share a chain, in the interpreter: replacing
# and removing the middle entry keeps both neighbours. Always removing the
# first entry would pass a test that only removes the first key. Each
# allocation fails once, and then the program ends with 42.
. "$here/lib-core.sh"
mkdir -p chain/src
cp "$root/examples/0.2/kvstore/Kamotsu.toml" chain/
file chain/src/main.mkt \
'use std::collections::HashMap;

fn byte(x: u8) -> Result<Vec<u8>, AllocError> uses alloc {
    let mut v: Vec<u8> = vec_new();
    let reserved = vec_try_reserve(&mut v, 1);
    if !reserved {
        return Err(AllocError {});
    }
    vec_push(&mut v, x);
    Ok(v)
}

fn exercise() -> Result<(), AllocError> uses alloc {
    let mut t: HashMap<String, Vec<u8>> = HashMap::new();
    let a = t.try_insert(String::try_from("A")?, byte(1)?)?;
    let e = t.try_insert(String::try_from("E")?, byte(2)?)?;
    let i = t.try_insert(String::try_from("I")?, byte(3)?)?;
    assert a == None && e == None && i == None;
    // Preparing the arguments can fail. Replacing a present key does
    // not grow the chain, so an error from try_insert itself is a bug.
    let updated = t.try_insert(String::try_from("E")?, byte(4)?);
    assert match updated { Ok(Some(v)) => v@ == [2], _ => false };
    let key = String::try_from("E")?;
    let copy = t.try_get_clone(&key)?;
    match copy {
        Some(bytes) => {
            let mut owned = bytes;
            assert owned@ == [4];
            owned[0] = 5;
            assert owned@ == [5] && t@.get(b"E") == Some([4]);
        }
        None => { assert false; }
    }
    let removed = t.remove(&key);
    assert match removed { Some(v) => v@ == [4], None => false };
    // A miss has no bytes to copy and must not need an allocation.
    let miss = t.try_get_clone(&key);
    assert miss == Ok(None);
    assert !t@.contains_key(b"E") && t@.dom().len() == 2;
    assert t@.get(b"A") == Some([1]) && t@.get(b"I") == Some([3]);
    Ok(())
}

fn main() -> u8 uses alloc {
    match exercise() { Ok(_) => 0, Err(_) => 42 }
}'
core chain chain.json
# The status, and no assertion that is broken or that nobody could decide.
ends() { # STATUS [ALLOCATION]
    ended=0
    interpret run chain.json --message-format json ${2+--alloc-fail-at "$2"} > out 2> err || ended=$?
    must test "$ended" = "$1"
    must grep -q "\"exit_status\":$1,.*\"kind\":\"run\".*\"unknown_checks\":0}" err
    if grep -q '"kind":"diagnostic"' err; then cat out err >&2; exit 1; fi
}
ends 0
allocations=$(sed -n 's/.*{"allocations":\([0-9]*\),.*/\1/p' err)
must test "$allocations" -gt 0
note 'every assertion holds, and the program ends with 0'
number=1
while [ "$number" -le "$allocations" ]; do
    ends 42 "$number"
    number=$((number+1))
done
note "each of its $allocations allocations fails once, and the program ends with 42"
