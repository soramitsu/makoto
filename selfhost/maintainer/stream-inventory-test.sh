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
