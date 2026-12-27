#!/bin/sh
# Stable plans, source generation and rejection of malformed counterexamples.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-render.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$here/build.sh" "$tmp"
cd "$tmp"
driver=target/debug/s1_render
templates="$here/templates"

digest() {
    if command -v sha256sum >/dev/null; then
        actual=$(sha256sum "$1")
    else
        actual=$(shasum -a 256 "$1")
    fi
    if [ "${actual%% *}" != "$2" ]; then
        echo "Changed S1 $1" >&2
        exit 1
    fi
}

reject() {
    if "$driver" "$@" >out 2>error; then
        echo "Expected S1 rejection for $*" >&2
        exit 1
    fi
    grep -q '^invalid S1 evidence or counterexample$' error
}

# Preserve the original 37 modules, 202 baseline names and 194 controls.
for family in Extended Tuple Mutable Control Projection Linear Dynamic SignedScale SignedSlice DualSlice; do
    "$driver" --plan "$here/fixtures/$family.json"
done > plan
digest plan 635789a0871810dea2c44b647450937c1527724c1756f24279f91ab8b1aca9b1
sed 's/"Pair"/"Bad.Name"/' "$here/fixtures/Tuple.json" > bad
reject --plan bad

echo '{"family":"SignedScale","action":"source","args":[10,-3,4,-7,8,30,40,-307,408]}' > request
"$driver" "$templates" request > source
digest source 1a0b474c8b13f55c3ea30644509058bc904377c18c707c2ab364410d0cb0fb75
sed 's/,-307//' request > bad
reject "$templates" bad

printf abc > core
printf b > before
printf x > after
"$driver" --edit core before after > changed
test "$(cat changed)" = axc
reject --edit changed before after
reject --first-of-two core before after
printf bbc > repeated
reject --edit repeated before after
"$driver" --first-of-two repeated before after > changed
test "$(cat changed)" = xbc

for term in tree inventory probe shape; do printf '%s' "$term" > "$term"; done
cat > sample <<'JSON'
{"family":"Multi","case":"Case","edit":"Edit","last":true,
 "observed":"goal","failed":"goal","row":2,"index":1,"binders":["v_p","x","w_q"],
 "ints":{"x":9},"lengths":[4,1],"flags":false}
JSON
"$driver" "$templates" sample core tree inventory probe shape > witness
grep -Fq '(3, 0x636261)' witness
grep -Fq '([0, 9, 0] : List Int)' witness
grep -Fq '([4, 0, 1] : List Nat)' witness
grep -Fq 'observed.rows[1]? = some probe' witness
for edit in 's/"x":9/"z":9/' 's/"row":2/"row":1/' 's/"failed":"goal"/"failed":"wrong"/' \
    's/\[4,1\]/[4]/' 's/"flags":false/"flags":0/'; do
    sed "$edit" sample > bad
    if cmp -s sample bad; then exit 1; fi
    reject "$templates" bad core tree inventory probe shape
done

echo '{"family":"Cross","case":"Case","edit":"Edit","row":1,"index":0,"failed":"g","observed":"g","binders":["x","y"],"ints":[0,1],"lengths":[0,1],"flags":[true,false],"options":[null,2]}' > cross
"$driver" "$templates" cross core tree inventory probe shape > witness
grep -Fq '[none, some 2]' witness
sed 's/\[null,2\]/[null]/' cross > bad
reject "$templates" bad core tree inventory probe shape
echo 'S1 plans, signed source, precise source edits and counterexample checks passed.'

# Check every refusal, including the first note identifying its caller.
cat > heap <<'JSON'
{"family":"Heap",
 "missing":[["","a","f"],["","b","g"],["","c","h"],["","d","i"],["","e","j"],["","f","k"]],
 "diagnostics":[["U0007","a",["f"]],["U0007","b",["g"]],["U0007","c",["h"]],
                ["U0007","d",["i"]],["U0007","e",["j"]],["U0007","f",["k","more"]]]}
JSON
"$driver" "$templates" heap
for edit in 's/U0007/U0008/' 's/"k","more"/"more","k"/' 's/"b",\["g"\]/"a",["g"]/'; do
    sed "$edit" heap > bad
    if cmp -s heap bad; then exit 1; fi
    reject "$templates" bad
done
echo '{"family":"SignedScale","action":"probe","args":[1,2,3,4,5,6,7,8,9],"row":7,"expected":"g","failed":"g","values":[10,-3,-7]}' > signed
"$driver" "$templates" signed core tree inventory probe > witness
grep -Fq 'probe model 10 (-3) (-7)' witness
sed 's/"expected":"g"/"expected":"stale"/' signed > bad
reject "$templates" bad core tree inventory probe
echo 'S1 heap diagnostic and signed cut checks passed.'
