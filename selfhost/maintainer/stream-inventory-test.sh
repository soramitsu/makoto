#!/bin/sh
# Independent, byte-exact source and record group reference.
set -eu
reader=$1
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-stream-inventory.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
sha() {
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$1")
    else
        sum=$(shasum -a 256 < "$1")
    fi
    printf '%s' "${sum%% *}"
}
printf 'program\n' > "$work/input"
printf 'D\n"quoted"\\\000' > "$work/defs"
printf 'm::f#d.refinement.1\000first\000m::f#s2.bounds.1\000second\nline\000' > "$work/f"
printf 'm::g#s1.overflow.1\000∀\000' > "$work/g"
printf 'm::@example1#d.example.1\000X\000n::@example2#d.example.2\000Y\000' > "$work/examples"
for part in input defs f g examples; do
    sha "$work/$part"
done > "$work/hashes"
printf 'makoto-inventory-stream/1 5 sha256:%s\n' "$(sha "$work/hashes")" > "$work/expected"
prefix='{"definitions":"D\n\"quoted\"\\","selected":null,"selections":null,"statements":['
f='["m::f#d.refinement.1","first"],["m::f#s2.bounds.1","second\nline"]'
g='["m::g#s1.overflow.1","∀"]'
examples='["m::@example1#d.example.1","X"],["n::@example2#d.example.2","Y"]'
json="$prefix$f,$g,$examples]}"
printf %s "$json" > "$work/export"
"$reader" "$work/input" < "$work/export" > "$work/result"
cmp "$work/result" "$work/expected"
# A change to the program or the record order must change the summary.
printf 'edited\n' > "$work/edited"
"$reader" "$work/edited" < "$work/export" > "$work/result"
if cmp -s "$work/result" "$work/expected"; then exit 1; fi
printf %s "$prefix$g,$f,$examples]}" > "$work/reversed"
"$reader" "$work/input" < "$work/reversed" > "$work/result"
if cmp -s "$work/result" "$work/expected"; then exit 1; fi
reject() {
    code=$1
    data=$2
    shift 2
    printf %s "$data" > "$work/bad"
    rc=0
    "$reader" "$@" < "$work/bad" > "$work/result" || rc=$?
    [ "$rc" = "$code" ] && [ ! -s "$work/result" ] || exit 1
}
reject 2 "$json"
reject 2 "$json" "$work/missing"
reject 2 "$json" "$work/input" extra
: > "$work/empty"
reject 2 "$json" "$work/empty"
reject 1 "" "$work/input"
reject 1 "$json " "$work/input"
reject 1 "$prefix$f,$g" "$work/input"
reject 1 "$prefix]}" "$work/input"
reject 1 "$prefix$examples,$f]}" "$work/input"
reject 1 "$(printf %s "$json" | sed 's/selected":null/selected":[]/')" "$work/input"
reject 1 "$(printf %s "$json" | sed 's/selections":null/selections":[]/')" "$work/input"
for invalid in 'no_hash' 'm::x#' 'm::#d' 'm:::f#d' 'm::x#d#s' 'm::@exampleZ#d' 'm::x#d x'; do
    reject 1 "${prefix}[\"$invalid\",\"A\"]]}" "$work/input"
done
reject 1 "$prefix"'["m::f#d",""]]}' "$work/input"
reject 1 "$prefix"'["m::f#d","A\u0000B"]]}' "$work/input"
echo 'The independent summary matched five records in three groups, detected two edits and refused 20 invalid inputs.'
# Rebuild the wire format independently. No framing data comes from
# the stream being compared. Test both the first and the final group.
frame() {
    length=$(wc -c < "$1")
    printf '%d\n' "$length"
    cat "$1"
}
{
    printf '%s\n' "$(sha "$work/input")"
    for part in defs f g examples; do frame "$work/$part"; done
} > "$work/groups"
"$reader" "$work/input" --compare-groups "$work/groups" < "$work/export" > "$work/result"
cmp "$work/result" "$work/expected"
mismatch() {
    rc=0
    "$reader" "$work/input" --compare-groups "$work/changed" < "$work/export" > "$work/result" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] && [ ! -s "$work/result" ] || exit 1
    grep -Fxq "$1" "$work/error"
}
{
    printf '%s\n' "$(sha "$work/edited")"
    for part in defs f g examples; do frame "$work/$part"; done
} > "$work/changed"
mismatch 'Inventory mismatch in source digest'
{
    printf '%s\n' "$(sha "$work/input")"
    printf 0
    frame "$work/defs"
} > "$work/changed"
mismatch 'Inventory mismatch in definitions'
{
    printf '%s\n' "$(sha "$work/input")"
    for part in defs g f examples; do frame "$work/$part"; done
} > "$work/changed"
mismatch 'Inventory mismatch in m::f'
tr 'Y' 'Z' < "$work/groups" > "$work/changed"
mismatch 'Inventory mismatch in @example'
{
    printf '%s\n' "$(sha "$work/input")"
    for part in defs f; do frame "$work/$part"; done
} > "$work/changed"
mismatch 'Inventory mismatch in m::g'
cat "$work/groups" "$work/g" > "$work/changed"
mismatch 'Expected end of inventory'
# Place a difference in the second read of a single statement.
printf '%020000d' 0 > "$work/long"
printf '%s["m::f#s1.bounds.1","%s"]]}' "$prefix" "$(cat "$work/long")" > "$work/json"
printf 'm::f#s1.bounds.1\000%s\000' "$(cat "$work/long")" > "$work/body"
{
    printf '%s\n' "$(sha "$work/input")"
    frame "$work/defs"
    frame "$work/body"
} > "$work/groups"
"$reader" "$work/input" < "$work/json" > "$work/long.pin"
"$reader" "$work/input" --compare-groups "$work/groups" < "$work/json" > "$work/result"
cmp "$work/result" "$work/long.pin"
printf '1' | dd conv=notrunc bs=1 seek=19000 of="$work/groups" 2>/dev/null
rc=0
"$reader" "$work/input" --compare-groups "$work/groups" < "$work/json" > "$work/result" 2> "$work/error" || rc=$?
[ "$rc" = 1 ] && [ ! -s "$work/result" ] || exit 1
grep -Fxq 'Inventory mismatch in m::f' "$work/error"
reject 2 "$json" "$work/input" --compare-groups
reject 2 "$json" "$work/input" --compare-groups "$work/missing"
reject 2 "$json" "$work/input" --compare-groups "$work/groups" extra
reject 2 "$json" "$work/input" --compare "$work/groups"
echo 'Compared all group bytes and detected seven mismatches, including an edit across a read boundary.'
