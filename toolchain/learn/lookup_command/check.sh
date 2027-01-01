#!/bin/sh
# Check the guarded lookup against what `kamotsu learn` printed and wrote.
#   check.sh COMPILER PROGRAMS [REPLAY]
# PROGRAMS is the directory of makotoc and kamotsu with their stages. REPLAY
# is the independent program of ../writers/check.sh --build-replay and is
# built when it is missing.
# recorded/lookup.txt has one case for each table of keys, from kamotsu at
# revision 48cecfbf with --selection static:
#   package     which package, `names` and `hidden` are made here
#   keys        the file, or a word for one that is made here
#   model       the member of learn.json
#   validation  the same, with the steps of both functions
#   text        the lines of the command about them
#   core        the identity of the checked package with the new body
#   proof       the obligations that its replay accepted, all without an
#               assumption
#   source      the digest of src/search.mkt
# The new body is written into the package, which is then compiled and proved
# again by PROGRAMS. The replay program knows neither the stride nor the
# comparison: it calls both functions of the proved Core, for the learned
# keys and for keys that were not learned.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then echo "usage: check.sh COMPILER PROGRAMS [REPLAY]" >&2; exit 2; fi
absolute() { case "$1" in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
compiler=$(absolute "$1")
programs=$(absolute "$2")
replay=${3:+$(absolute "$3")}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
example=$here/../../../examples/learn
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-lookup.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C HOME="$tmp" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp"
teacher=search::binary_search
target=search::lookup
OPTIMIZE=${OPTIMIZE:--O0} sh "$here/build.sh" "$compiler" "$tmp/lookup" "$tmp/tests"
"$tmp/tests"
if [ -z "$replay" ]; then
    replay=$tmp/replay
    OPTIMIZE=${OPTIMIZE:--O0} sh "$here/../writers/check.sh" --build-replay "$compiler" "$replay"
fi

fail() { echo "$1" >&2; exit 1; }
hash() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
core_of() { # PACKAGE FILE
    "$programs/makotoc" emit-core "$tmp/$1" > "$tmp/$2" 2> "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
}
for name in first names hidden other turned; do
    mkdir "$tmp/$name"
    cp -R "$example/Kamotsu.toml" "$example/src" "$tmp/$name"
done
core_of first core

# Files that are refused, before anything else is said.
refuse() { # KEYS MESSAGE
    code=0
    (cd "$tmp" && ./lookup first/src/search.mkt core "$teacher" "$target" "$1" new.mkt) > "$tmp/out" 2> "$tmp/err" || code=$?
    printf '%s\n' "$2" > "$tmp/want"
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] && [ ! -e "$tmp/new.mkt" ] && cmp "$tmp/want" "$tmp/err" || fail "another refusal for $1"
}
mkdir "$tmp/folder"
awk 'BEGIN { printf "["; for (i = 0; i < 65535; i++) printf "%s%d", i ? "," : "", 5*i; printf "]" }' > "$tmp/most"
awk 'BEGIN { printf "["; for (i = 0; i < 65536; i++) printf "%s%d", i ? "," : "", 5*i; printf "]" }' > "$tmp/more"
awk 'BEGIN { printf "[1,2,3]"; for (i = 7; i < 1048576; i++) printf " " }' > "$tmp/full"
{ cat "$tmp/full"; printf ' '; } > "$tmp/over"
number='--keys requires 1 to 65535 non-decreasing u32 keys'
refuse absent 'cannot read absent: No such file or directory (os error 2)'
refuse full/keys 'cannot read full/keys: Not a directory (os error 20)'
refuse folder 'cannot read folder: Is a directory (os error 21)'
refuse over '--keys exceeds 1 MiB'
refuse more "$number"
line=0
for keys in '[]' '[7, 4]' '[0,2,1]' '[4, 4]' '[0,0,1]' '[' '[0, -1]' '[0, 4294967296]'; do
    line=$((line+1))
    printf '%s' "$keys" > "$tmp/table"
    refuse table "$(sed -n "${line}p" "$here/recorded/refused.txt")"
done

# A signature and a contract are asked before the file. The first package has
# a function with a u16 key, the second one a clause in another order.
printf '\npub fn other(data: &[u32], target: u16) -> Option<usize> {\n    None\n}\n' >> "$tmp/other/src/search.mkt"
printf '\npub fn other(data: &[u32], target: u16) -> Option<usize>\n    ensures result == None;\n\nexample other([1], 1) admits None;\nexample other([1], 1) forbids Some(0);\n' \
    >> "$tmp/other/src/search.spec.mkt"
awk '/^pub fn lookup/ { inside = 1 } inside && sub(/data\[k\] == target/, "target == data[k]") { inside = 0 } { print }' \
    "$tmp/first/src/search.spec.mkt" > "$tmp/turned/src/search.spec.mkt"
barred() { # PACKAGE TEACHER TARGET MESSAGE
    core_of "$1" barred
    code=0
    "$tmp/lookup" "$tmp/$1/src/search.mkt" "$tmp/barred" "$2" "$3" absent > "$tmp/out" 2> "$tmp/err" || code=$?
    printf '%s\n' "$4" > "$tmp/want"
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] && cmp "$tmp/want" "$tmp/err" || fail "another refusal for $2 and $3"
}
signature='ineligible signature for `search::other`, expected fn(&[u32], u32) -> Option<usize>'
barred other "$teacher" search::other "$signature"
barred other search::other "$target" "$signature"
barred turned "$teacher" "$target" 'guarded lookup needs matching requires and ensures clauses'

# The same search twice in one program agrees. An index of an equal key and an
# index outside the keys do not, even when both functions give the last one.
# ../lookup/replay-check.sh derives the 103 steps and has the same change.
golden=$here/../../../crates/makoto-core/tests/golden/search.core.json
printf 'pub fn second(data: &[u32], target: u32) -> Option<usize> {\n    None\n}\n' > "$tmp/second.mkt"
printf '[9,9,11]' > "$tmp/ties"
jq -cS '.fns += [(.fns[-1] | .name.name = "second")]' "$golden" > "$tmp/pair"
sed 's/"Some":{"Copy":7}/"Some":{"Copy":2}/2' "$tmp/pair" > "$tmp/changed"
sed 's/"Some":{"Copy":7}/"Some":{"Copy":3}/g' "$tmp/pair" > "$tmp/wrong"
"$tmp/lookup" "$tmp/second.mkt" "$tmp/pair" "$teacher" search::second "$tmp/ties" > "$tmp/out"
grep -Fq '"probe_queries":4,"teacher_steps":103}' "$tmp/out" || fail 'another comparison of the same search'
for name in changed wrong; do
    code=0
    "$tmp/lookup" "$tmp/second.mkt" "$tmp/$name" "$teacher" search::second "$tmp/ties" > "$tmp/out" 2> "$tmp/err" || code=$?
    echo 'lookup comparison failed for key 9 on the first 3 entries' > "$tmp/want"
    [ "$code" = 1 ] && [ ! -s "$tmp/out" ] && cmp "$tmp/want" "$tmp/err" || fail "a $name index was accepted"
done

# The first names that the rank could have belong to the parameters and to the
# teacher, or a parameter is called like the teacher.
sed -e 's/binary_search/k__/g' -e '/^pub fn lookup/,$ { s/data/k/g; s/target/k_/g; }' "$tmp/first/src/search.mkt" > "$tmp/names/src/search.mkt"
sed -e 's/binary_search/k__/g' -e 's/Some(k) => k < data.len() && data\[k\]/Some(n) => n < data.len() \&\& data[n]/' \
    -e '/^pub fn lookup/,/};/ { s/data/k/g; s/target/k_/g; }' "$tmp/first/src/search.spec.mkt" > "$tmp/names/src/search.spec.mkt"
sed '/^pub fn lookup/,$ s/target/binary_search/g' "$tmp/first/src/search.mkt" > "$tmp/hidden/src/search.mkt"
sed '/^pub fn lookup/,/};/ s/target/binary_search/g' "$tmp/first/src/search.spec.mkt" > "$tmp/hidden/src/search.spec.mkt"

# One learned package for each case.
checked=0
learned() {
    checked=$((checked+1))
    case "$keys" in most|full) file=$tmp/$keys ;; example) file=$example/keys.json ;; *) file=$tmp/table; printf '%s' "$keys" > "$file" ;; esac
    if [ "$package" != "$last" ]; then core_of "$package" core; fi
    last=$package
    if [ "$package" = names ]; then teacher=search::k__; else teacher=search::binary_search; fi
    rm -rf "$tmp/second"
    cp -R "$tmp/$package" "$tmp/second"
    rm "$tmp/second/src/search.mkt"
    "$tmp/lookup" "$tmp/$package/src/search.mkt" "$tmp/core" "$teacher" "$target" "$file" "$tmp/second/src/search.mkt"
    [ "$(hash "$tmp/second/src/search.mkt")" = "$source" ] || fail "another body for $keys"
    core_of second learned
    grep -Fq "Core sha256:$core)" "$tmp/log" || fail "another program for $keys"
    grep -Fq "proof replay accepted all $proof obligations" "$tmp/log" || fail "another proof for $keys"
    "$programs/makotoc" obligations "$tmp/second" 2> "$tmp/log" > "$tmp/goals" || { cat "$tmp/log" >&2; exit 1; }
    grep -Fq "generated $proof obligations " "$tmp/log" && grep -Fq 'ledger: 0 entries' "$tmp/log" || fail "an assumption for $keys"
    "$tmp/lookup" "$tmp/second/src/search.mkt" "$tmp/learned" "$teacher" "$target" "$file" > "$tmp/out"
    cmp "$tmp/want" "$tmp/out" || fail "another report for $keys"
    if [ "$keys" = example ]; then
        # A measurement has all keys in their order and then both ends of u32.
        { jq -r 'to_entries[] | "\(.value) \(.key) \(.key)"' "$file"; echo '0 none none'; echo '4294967295 none none'; } > "$tmp/rows"
        "$tmp/lookup" "$tmp/second/src/search.mkt" "$tmp/learned" "$teacher" "$target" "$file" --rows > "$tmp/out"
        cmp "$tmp/rows" "$tmp/out" || fail 'other rows for the measurement'
        "$programs/kamotsu" --package "$tmp/second" test > "$tmp/out" 2> "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
        grep -Fq '20 of 20 tests and examples passed' "$tmp/log" || fail 'other tests of the learned package'
    fi
}
replayed() { # KEYS INDICES
    printf '%s' "$1" > "$tmp/unseen"
    "$replay" --lookup "$tmp/learned" "$teacher" "$tmp/unseen" "$target" > "$tmp/out"
    grep -Fq "\"indices\":$2," "$tmp/out" || fail "another index in $1"
}
# The keys of the case, with the same steps, and tables that were not learned.
# In the first two the prediction may hit an end of a run of equal keys, where
# the index of the teacher is in the middle.
unseen() {
    "$replay" --lookup "$tmp/learned" "$teacher" "$file" "$target" > "$tmp/out"
    grep -Fq "$(sed -n 's/^{"candidate_steps":\([0-9]*\),.*"teacher_steps":\([0-9]*\)}$/"teacher_steps":\2,"candidate_steps":\1}/p' "$tmp/want")" "$tmp/out" \
        || fail "other steps in the replay for $keys"
    replayed '[2,2,2]' '[null,1,null]'
    replayed '[26,26,26]' '[null,1,null]'
    replayed '[0,19,24]' '[0,1,2,null]'
    replayed '[7,13,20,20,31,4294967295]' '[null,0,1,3,4,5]'
}
last=first
while IFS= read -r line; do
    text=${line#*: }
    case "$line" in
        'package: '*) package=$text ;;
        'keys: '*) keys=$text; : > "$tmp/want" ;;
        'core: '*) core=$text ;;
        'proof: '*) proof=$text ;;
        'source: '*) source=$text ;;
        'model: '*|'validation: '*|'text: '*) printf '%s\n' "$text" >> "$tmp/want" ;;
        '') learned; unseen ;;
        *) fail "unknown line $line" ;;
    esac
done < "$here/recorded/lookup.txt"
echo "Learned lookups for $checked tables agree with the recorded packages, and unseen keys with the teacher."
