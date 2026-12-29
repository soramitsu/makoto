#!/bin/sh
# A four-group, fourteen-goal package. source.stream comes from the
# independent export_identity_inventory observer and stream-inventory.
set -eu
derive=$1
driver=$2
issuer=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
fixture=$here/maintainer/complete-replay
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-source-groups.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
pkg="$work/source package"
lock=$work/lock
pin=$fixture/source.stream
input=$work/input
claims=$work/claims
wire=$work/proofs
bad=$work/bad
cp -R "$fixture/package" "$pkg"

reject() {
    rc=0
    "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ]; then
        printf 'Unexpected result %s for %s\n' "$rc" "$*" >&2
        exit 1
    fi
}
digest_hex() {
    shasum -a 256 | cut -d ' ' -f 1 | tr -d '\n'
}
frame() {
    for part do
        printf '%d\n' "$(wc -c < "$part")"
        cat "$part"
    done
}
inventory() {
    printf 'makoto-inventory-stream/1 14 sha256:'
    for item do digest_hex < "$item"; done | digest_hex
    printf '\n'
}
group_claims() {
    digest_hex < "$1"
    printf '\n'
    shift
    frame "$@"
}

# Bound the flat fixture independently before using its offsets. The
# first group contains only definitions. The two functions have three
# goals apiece. The eight example goals share the last group.
"$driver" source "$pkg" > "$input"
"$driver" lock "$pkg" > "$lock"
printf 'makoto-seed/1 %s\n' "$(cut -d ' ' -f 3 "$fixture/source.binary")" | cmp - "$lock"
"$derive" inventory-full "$input" > "$work/flat"
[ "sha256:$(digest_hex < "$work/flat")" = "$(cut -d ' ' -f 5 "$fixture/source.binary")" ]
defs=$work/defs
first=$work/first
second=$work/second
last=$work/examples
dd if="$work/flat" bs=1 count=117 > "$defs" 2>/dev/null
dd if="$work/flat" bs=1 skip=117 count=1249 > "$first" 2>/dev/null
dd if="$work/flat" bs=1 skip=1366 count=2244 > "$second" 2>/dev/null
dd if="$work/flat" bs=1 skip=3610 > "$last" 2>/dev/null
inventory "$input" "$defs" "$first" "$second" "$last" | cmp - "$pin"
group_claims "$input" "$defs" "$first" "$second" "$last" > "$claims"
"$issuer" issue-groups-v1 "$lock" "$pin" "$claims" > "$wire"

# Compute the domain-separated evidence identity outside the issuer.
# Generate the same goals through its unframed path to check every byte.
base=$( { printf 'makoto.source-stream.v1\000'; cat "$lock" "$pin"; } | digest_hex)
"$issuer" produce "sha256:$base" "$work/flat" > "$work/lines"
[ "$(wc -l < "$work/lines")" -eq 14 ]
a=$work/a
b=$work/b
c=$work/c
empty=$work/empty
: > "$empty"
sed -n '1,3p' "$work/lines" > "$a"
sed -n '4,6p' "$work/lines" > "$b"
sed -n '7,$p' "$work/lines" > "$c"
frame "$empty" "$a" "$b" "$c" | cmp - "$wire"

# No prefix of an incomplete, mislabeled or malformed stream may escape.
deny_claims() {
    reject "$issuer" issue-groups-v1 "$lock" "$pin" "$bad"
}
for header in '' 0 00 0117 -1 +117 67108865 100000000; do
    { digest_hex < "$input"; printf '\n%s\n' "$header"; cat "$defs"; frame "$first" "$second" "$last"; } > "$bad"
    deny_claims
done
{ printf '%064d\n' 0; frame "$defs" "$first" "$second" "$last"; } > "$bad"
deny_claims
group_claims "$input" "$defs" "$second" "$first" "$last" > "$bad"
deny_claims
group_claims "$input" "$defs" "$first" "$second" > "$bad"
deny_claims
dd if="$claims" bs=1 count="$(($(wc -c < "$claims") - 1))" > "$bad" 2>/dev/null
deny_claims
for extra in '0\n' '1' '2\nx'; do
    { cat "$claims"; printf '%b' "$extra"; } > "$bad"
    deny_claims
done
for edit in 's/ 14 / 13 /' 's/ 14 / 014 /' 's/sha256:./sha256:X/' 's/stream\/1/stream\/2/'; do
    sed "$edit" "$pin" > "$bad"
    reject "$issuer" issue-groups-v1 "$lock" "$bad" "$claims"
done
sed 's/seed\/1/seed\/2/' "$lock" > "$bad"
reject "$issuer" issue-groups-v1 "$bad" "$pin" "$claims"

# Even under fresh matching inventory hashes, malformed definitions,
# an empty identity and a false final goal must fail issuance.
printf 'bogus\000' > "$work/wrong-defs"
dd if="$last" bs=1 count=1757 > "$work/no-id" 2>/dev/null
cp "$work/no-id" "$work/false"
printf '\000True\000' >> "$work/no-id"
printf 'x\000False\000' >> "$work/false"
for pair in wrong-defs no-id false; do
    start=$defs
    end=$last
    if [ "$pair" = wrong-defs ]; then
        start=$work/wrong-defs
    else
        end=$work/$pair
    fi
    group_claims "$input" "$start" "$first" "$second" "$end" > "$bad"
    inventory "$input" "$start" "$first" "$second" "$end" > "$work/new.pin"
    reject "$issuer" issue-groups-v1 "$lock" "$work/new.pin" "$bad"
    reject "$issuer" issue-groups-v1 "$lock" "$work/new.pin" "$bad" --trace-first
done

# Well-formed inventories with correct receipts but the wrong
# input, boundaries or order. Only the verifier has the resolved source.
cat "$first" "$second" > "$work/merged"
issue_alternative() {
    label=$1
    origin=$2
    shift 2
    inventory "$origin" "$@" > "$work/$label.pin"
    group_claims "$origin" "$@" > "$work/$label.claims"
    "$issuer" issue-groups-v1 "$lock" "$work/$label.pin" "$work/$label.claims" > "$work/$label.proofs"
    [ -s "$work/$label.proofs" ]
}
printf "\n" | cat "$input" - > "$work/other.input"
issue_alternative wrong_input "$work/other.input" "$defs" "$first" "$second" "$last"
issue_alternative reversed "$input" "$defs" "$second" "$first" "$last"
issue_alternative regrouped "$input" "$defs" "$work/merged" "$last"

# Integrated verifier. The complete claim export is created exclusively.
exported=$work/exported
"$derive" export-groups-v1 "$pkg" "$lock" "$pin" "$exported" > "$work/out"
[ ! -s "$work/out" ]
cmp "$claims" "$exported"
printf 'preserved\n' > "$work/old"
ln -s "$work/old" "$work/link"
for destination in "$work/old" "$work/link"; do
    reject "$derive" export-groups-v1 "$pkg" "$lock" "$pin" "$destination"
    printf 'preserved\n' | cmp - "$work/old"
    [ -L "$work/link" ]
done
"$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$wire" > "$work/result"
printf '14 grouped source obligations verified.\n' | cmp - "$work/result"
for action in build build-checked; do
    "$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$wire" "--$action" > "$work/emitted.c"
    "$driver" "$action" "$pkg" > "$work/plain.c"
    cmp "$work/plain.c" "$work/emitted.c"
    [ -s "$work/emitted.c" ]
done
deny_export() {
    reject "$derive" export-groups-v1 "$pkg" "$lock" "$1" "$work/failed"
    [ ! -e "$work/failed" ] && [ ! -L "$work/failed" ] || exit 1
}
for label in reversed regrouped wrong_input; do
    deny_export "$work/$label.pin"
    reject "$derive" verify-groups-v1 "$pkg" "$lock" "$work/$label.pin" "$work/$label.proofs" --build
done
sed 's/ 14 / 13 /' "$pin" > "$bad"
deny_export "$bad"
reject "$derive" verify-groups-v1 "$pkg" "$lock" "$bad" "$wire" --build-checked

# No code or success line may escape on early or late evidence failure.
deny_proofs() {
    reject "$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$bad" --build
}
# The first sum needs a split on the regenerated term at offset 132.
# The left child closes after two rounds, the right after one. Each
# pair is (rounds, split term), with 1 marking a closed branch.
trace_wire() {
    sed "1s/,\"profile\":.*/,\"profile\":\"makoto-source-refutation\\/1\",\"steps\":[$1],\"weights\":[[1]]}/" "$a" > "$work/trace"
    frame "$empty" "$work/trace" "$b" "$c" > "$bad"
}
trace_wire 2,132,2,1,1,1
"$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$bad" > "$work/trace.result"
cmp "$work/result" "$work/trace.result"
"$issuer" issue-groups-v1 "$lock" "$pin" "$claims" --trace-first > "$work/traces"
grep -Fq '"steps":[2,132,2,1,1,1]' "$work/traces"
"$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$work/traces" --build > "$work/traced.c"
"$driver" build-locked "$pkg" "$lock" > "$work/locked.c"
cmp "$work/locked.c" "$work/traced.c"
for option in --trace '' --trace-first-extra; do
    code=0
    "$issuer" issue-groups-v1 "$lock" "$pin" "$claims" "$option" > "$work/out" 2> "$work/error" || code=$?
    [ "$code" = 2 ] && [ ! -s "$work/out" ] || exit 1
done
for steps in '' 2 2,1 2,132 2,132,2,1 2,132,1,1,2,1 2,132,2,1,1,1,1,1 \
    3,132,2,1,1,1 2,126,2,1,1,1 2,133,2,1,1,1 2,65536,2,1,1,1 \
    0,132,2,1,1,1 02,132,2,1,1,1 2,132,2,1,1,1, 2,132,2,1,1,0; do
    trace_wire "$steps"
    deny_proofs
done
trace_wire 2,132,2,1,1,1
for edit in '1s/refutation\/1/refutation\/2/' '1s/\[\[1\]\]/[[2]]/' '1s/advance/bad/' '1s/sha256:/sha255:/'; do
    sed "$edit" "$work/trace" > "$work/changed"
    frame "$empty" "$work/changed" "$b" "$c" > "$bad"
    deny_proofs
done
for header in '' 00 -1 +0 16777217 67108865; do
    { printf '%s\n' "$header"; frame "$a" "$b" "$c"; } > "$bad"
    deny_proofs
done
frame "$a" "$b" "$c" > "$bad"
deny_proofs
frame "$empty" "$a" "$empty" "$c" > "$bad"
deny_proofs
frame "$empty" "$b" "$a" "$c" > "$bad"
deny_proofs
frame "$empty" "$a" "$b" > "$bad"
deny_proofs
dd if="$wire" bs=1 count="$(($(wc -c < "$wire") - 1))" > "$bad" 2>/dev/null
deny_proofs
for extra in '0\n' '1' '2\nx'; do
    { cat "$wire"; printf '%b' "$extra"; } > "$bad"
    deny_proofs
done
for edit in '1d' '8d' '1p' '1s/window/renamed/' 's/\[\[1\]\]/[[0]]/' \
    '1s/"base":"sha256:./"base":"sha256:f/' '1s/"goal":"sha256:./"goal":"sha256:X/' \
    's/"contextual"/"direct"/' 's/}$//'; do
    sed "$edit" "$c" > "$work/changed"
    if cmp -s "$c" "$work/changed"; then exit 1; fi
    frame "$empty" "$a" "$b" "$work/changed" > "$bad"
    deny_proofs
done
reject "$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$empty" --build-checked

# The manifest log changes even though compiler input and statements do not.
printf '\n# second source log\n' >> "$pkg/Kamotsu.toml"
"$driver" lock "$pkg" > "$work/other.lock"
if cmp -s "$lock" "$work/other.lock"; then exit 1; fi
deny_export "$pin"
reject "$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$wire" --build
reject "$derive" verify-groups-v1 "$pkg" "$work/other.lock" "$pin" "$wire" --build
"$issuer" issue-groups-v1 "$work/other.lock" "$pin" "$claims" > "$work/other.proofs"
"$derive" verify-groups-v1 "$pkg" "$work/other.lock" "$pin" "$work/other.proofs" > "$work/again"
cmp "$work/result" "$work/again"
cp "$fixture/package/Kamotsu.toml" "$pkg/"
reject "$derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$work/other.proofs" --build-checked
echo 'Verified 14 grouped obligations, both translations, exclusive export, mutation and source binding controls.'
