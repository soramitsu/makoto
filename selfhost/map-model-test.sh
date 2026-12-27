#!/bin/sh
# Immutable byte maps exist only in the proof language.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-map-model.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
mod dict;
fn main() {
    proof { assert dict::suite(); }
}
#file dict
#spec dict
spec fn place(m: Map<Seq<u8>, Seq<u8>>, k: Seq<u8>, v: Seq<u8>) -> Map<Seq<u8>, Seq<u8>> {
    m.insert(k, v)
}
pub spec fn suite() -> bool {
    Map::empty().get(b"a") == None
        && !Map::empty::<Seq<u8>, Seq<u8>>().contains_key(b"")
        && Map::empty().insert(b"", b"").get(b"") == Some(b"")
        && Map::empty().insert(b"x", b"7").insert(b"x", b"5").get(b"x") == Some(b"5")
        && Map::empty().insert(b"a", b"7").get(b"b") == None
        && Map::empty().insert(b"k", b"a").remove(b"k") == Map::empty()
        && Map::empty().insert(b"x", b"a").insert(b"y", b"b") == Map::empty().insert(b"y", b"b").insert(b"x", b"a")
        && Map::empty().insert(b"x", b"a") != Map::empty().insert(b"x", b"b")
        && place(Map::empty(), b"one", b"two").contains_key(b"one")
        && Map::empty().dom().len() == 0
        && Map::empty().insert([97], []).insert(b"a", [49]).dom().len() == 1
        && Map::empty().insert([97], [49]).get(b"a") == Some([49])
        && Map::empty().insert([0], []).insert([1], []).remove([0]).dom().len() == 1
        && Map::empty().remove([1]).insert([1], [0]).insert([2], []).dom().len() == 2
}
EOF
refuse() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then exit 1; fi
    code=0
    "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" != 1 ]; then
        echo "unexpected compiler status $code for $1" >&2
        exit 1
    fi
}
traps() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    "$compiler" < "$tmp/bad" > "$tmp/bad.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/bad.c" -o "$tmp/bad-run"
    code=0
    "$tmp/bad-run" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" != 101 ]; then
        echo "missing trap for $1" >&2
        exit 1
    fi
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/run"
    "$tmp/run"
    refuse 's/Map<Seq<u8>, Seq<u8>>/Map<Seq<u8>, Seq<u16>>/'
    refuse 's/Map<Seq<u8>, Seq<u8>>/Map<Seq<u16>, Seq<u8>>/'
    refuse 's/Map<Seq<u8>, Seq<u8>>/Map<Seq<u8>>/'
    refuse 's/Map<Seq<u8>, Seq<u8>>/Map<Seq<u8>, Seq<u8>/'
    refuse 's/Map<Seq<u8>, Seq<u8>>/Map<Seq<u8>, Seq<u8>>>/'
    refuse 's/empty::<Seq<u8>, Seq<u8>>/empty::<Seq<u16>, Seq<u8>>/'
    refuse 's/empty::<Seq<u8>, Seq<u8>>/empty::<Seq<u8>, Seq<u16>>/'
    refuse 's/empty::<Seq<u8>, Seq<u8>>/empty::<Seq<u8>>/'
    refuse 's/empty::<Seq<u8>, Seq<u8>>/empty::<Seq<u8>, Seq<u8>/'
    refuse 's/empty().get(b"a")/empty(1).get(b"a")/'
    refuse 's/empty().get(b"a")/empty().get()/'
    refuse 's/empty().get(b"a")/empty().get(b"a", b"b")/'
    refuse 's/empty().get(b"a")/empty().get(0)/'
    refuse 's/get(b"a") == None/get(b"a") == Some(0)/'
    refuse 's/get(b"a") == None/get(b"a") == false/'
    refuse 's/get(b"a") == None/get(b"a") < None/'
    refuse 's/insert(k, v)/insert(k)/'
    refuse 's/insert(k, v)/insert(k, v, k)/'
    refuse 's/insert(k, v)/insert(false, v)/'
    refuse 's/insert(k, v)/insert(k, 0)/'
    refuse 's/insert(k, v)/remove(k, v)/'
    refuse 's/insert(k, v)/contains_key(k)/'
    refuse 's/insert(k, v)/absent(k, v)/'
    refuse 's/remove(b"k")/remove(false)/'
    refuse 's/contains_key(b"one")/contains_key(b"one", false)/'
    refuse 's/contains_key(b"one")/contains_key(Map::empty())/'
    refuse 's/fn main()/fn escape(m: Map<Seq<u8>, Seq<u8>>) {} fn main()/'
    refuse 's/fn main()/fn escape() -> Map<Seq<u8>, Seq<u8>> { Map::empty() } fn main()/'
    refuse 's/fn main()/fn escape(m: Option<Seq<u8>>) {} fn main()/'
    refuse 's/fn main() {/fn main() { let escaped = Map::empty();/'
    refuse 's/dom()/dom(0)/'
    refuse 's/dom().len()/dom().len(0)/'
    refuse 's/dom().len()/dom()/'
    refuse 's/insert(\[97\],/insert([256],/'
    refuse 's/Some(\[49\])/Some([true])/'
    refuse 's/get(b"a") == Some(\[49\])/get([999]) == Some([49])/'
    traps 's/dom().len() == 2/dom().len() == 1/'
    traps 's/Some(\[49\])/Some([50])/'
    traps 's/== Some(b"5")/== Some(b"7")/'
    traps 's/== Some(b"")/== None/'
    traps 's/remove(b"k")/remove(b"j")/'
    traps 's/!= Map::empty()/== Map::empty()/'
    traps 's/contains_key(b"one")/contains_key(b"two")/'
done
echo 'Byte map models passed insert, overwrite, lookup, removal, equality, 36 refusals and seven traps.'
