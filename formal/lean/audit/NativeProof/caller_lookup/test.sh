#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/caller-lookup.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${CALLER_LOOKUP:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build
    CALLER_LOOKUP=$work/target/debug/caller_lookup
fi
cd "$work"
reject() {
    local rc=0
    "$CALLER_LOOKUP" "$@" > out 2> err || rc=$?
    test "$rc" -eq 1
    test ! -s out
}

caller=$here/../table_cases.c
prelude=$here/prelude.c.inc
printf '%s' '"(k.len == key.f0.len && (!k.len || !memcmp(k.ptr, key.f0.ptr, k.len)))"' > expected
"$CALLER_LOOKUP" predicate "$caller" "$prelude" > actual
cmp expected actual
test "$("$CALLER_LOOKUP" source-edits "$caller" "$prelude" "$here/edits.jsonl")" -eq 25
"$CALLER_LOOKUP" prepare "$caller" "$prelude" "$here/probes.jsonl" > guarded
grep -q 'lookup_compare(k.ptr, key.f0.ptr, k.len)' guarded
reject prepare guarded "$prelude" "$here/probes.jsonl"
sed 's/!k.len ||/!k.len \&\&/' "$caller" > changed
reject predicate changed "$prelude"
sed '1d' "$here/probes.jsonl" > incomplete
reject prepare "$caller" "$prelude" incomplete

# Preserve the embedded zero and the direction of both operands.
printf 'K 1 0 0 12 24 3 3 97 0 100\nC 1 0 24 48 3 2\n' > raw
printf '%s' '[["K",1,0,0,12,24,3,3,97,0,100],["C",1,0,24,48,3,2]]' > expected
"$CALLER_LOOKUP" parse raw > actual
cmp expected actual
"$CALLER_LOOKUP" comparisons actual > grouped
grep -q '^\[\[\[24,48,3,2\]\]' grouped
for line in 'K 1 0 0 12 24 3 3 97 100' 'K 1 0 0 12 24 1 1 256' \
            'C 1 0 024 48 3 2' 'Q 1 0 18446744073709551616 1 1 1' 'P 1 0 0 1 0 0 1'; do
    printf '%s\n' "$line" > changed
    reject parse changed
done
echo 'Checked the pinned lookup, 25 source edits and candidate and comparison fields'
