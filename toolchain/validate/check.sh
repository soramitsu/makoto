#!/bin/sh
# Check the Core validator, its printer and the shared type helpers.
# usage: check.sh [COMPILER]   (default target/toolchain/makoto-seed)
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/core-validate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
here=toolchain/validate
std="bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 json_object json_text byte_index file_args file_buffer file_snapshot path fs"
modules="toolchain/core/wire toolchain/core/declarations toolchain/core/execution toolchain/core/specs
    toolchain/image/image toolchain/image/core_ids toolchain/image/core_types
    $here/val_print $here/val_diag $here/val_types $here/val_spec $here/val_flow $here/val_profile
    $here/val_body $here/val_records $here/val_graph $here/val_items"
sh toolchain/build-tool.sh "$compiler" $here/main.mkt "$tmp/core-check" --std "$std" -- $modules
sh toolchain/build-tool.sh "$compiler" $here/cases.mkt "$tmp/core-cases" --tests "$tmp/tests" \
    --std "$std" -- $modules $here/val_asm $here/val_test_types
"$tmp/tests" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; exit 1; }

# The stored programs come from the compiler, so all of them are well formed.
golden=crates/makoto-core/tests/golden
count=0
while read -r name digest; do
    "$tmp/core-check" validate "$golden/$name.core.json" > "$tmp/out" || {
        cat "$tmp/out" >&2; echo "check.sh: refused $name" >&2; exit 1; }
    test ! -s "$tmp/out"
    "$tmp/core-check" print "$golden/$name.core.json" > "$tmp/listing"
    head -1 "$tmp/listing" | grep '^package ' > /dev/null
    count=$((count+1))
done < "$golden/digests.txt"
test "$count" = 8

# Every rule, with the code and the text of its refusal.
"$tmp/core-cases" run $here/cases/samples.txt $here/cases/core.txt $here/cases/malformed.txt \
    $here/cases/profile_02.txt $here/cases/predicate_cycles.txt $here/cases/reject.txt \
    $here/cases/print.txt $here/cases/rules.txt

"$tmp/core-cases" emit $here/cases/samples.txt aggregates > "$tmp/colors.json"
"$tmp/core-check" validate "$tmp/colors.json"

# The driver fails on a refused program and on input that is not Core.
sed 's/"entry":[0-9]*/"entry":null/' "$golden/fill.core.json" > "$tmp/bad.json"
if "$tmp/core-check" validate "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then
    echo "check.sh: accepted a program without an entry" >&2; exit 1; fi
grep '^error\[E0900\]: internal compiler error: ill-formed Core: ' "$tmp/out" > /dev/null
test "$(head -1 "$tmp/err")" = "core-check: refused"
# The decoder reads a payload table without fields as absent.
sed 's/"name":"Color"},/&"payloads":[[],[],[]],/' "$tmp/colors.json" > "$tmp/bad.json"
if cmp -s "$tmp/colors.json" "$tmp/bad.json" || "$tmp/core-check" validate "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then
    echo "check.sh: accepted a second spelling of one program" >&2; exit 1; fi
test ! -s "$tmp/out"
# A byte string may hold 65535 bytes, as many as an array has elements.
cat > "$tmp/long.txt" <<'EOF'
base long
(package long)
(fn main::f () () (temp t0 (Array u8 65535)) (do (let t0 "abc") (return)))
end
EOF
"$tmp/core-cases" emit "$tmp/long.txt" long > "$tmp/long.json"
for n in 65535 65536; do
    awk -v n=$n '{ at = index($0,"[97,98,99]"); printf "%s[0", substr($0,1,at-1)
        for (i = 1; i < n; i++) printf ",0"
        print "]" substr($0,at+10) }' "$tmp/long.json" > "$tmp/bytes.json"
    if "$tmp/core-check" partial "$tmp/bytes.json" > "$tmp/out" 2> "$tmp/err"; then accepted=yes; else accepted=no; fi
    case "$n $accepted $(grep -c '^error\[E0902\]' "$tmp/out")" in
        "65535 yes 0"|"65536 no 1") ;;
        *) echo "check.sh: wrong answer for a string of $n bytes" >&2; exit 1 ;;
    esac
done
echo '{}' > "$tmp/bad.json"
for mode in validate print; do
    if "$tmp/core-check" $mode "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then
        echo "check.sh: accepted an empty object" >&2; exit 1; fi
    test ! -s "$tmp/out"
done
echo "Core validator: 8 stored programs, every case"
