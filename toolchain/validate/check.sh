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

# Run a command with a limit of 60 s of processor time, so that a computation
# that does not end is a failure and a busy machine is not.
limited() { (ulimit -t 60; exec "$@") < /dev/null; }
case $(uname -s) in
    MINGW*|MSYS*|CYGWIN*)
        # Git Bash has no CPU limit. Use the harness's wall-clock allowance.
        timeout --version 2>/dev/null | grep -q coreutils || { echo "validate: GNU timeout required" >&2; exit 1; }
        limited() { timeout 600 "$@" < /dev/null; } ;;
esac

limited "$tmp/tests" > "$tmp/out" 2>&1 || { cat "$tmp/out" >&2; exit 1; }

# The stored programs come from the compiler, so all of them are well formed.
# cases/listings holds the listings that the reference compiler prints
# (emit-core --pretty) for the packages it can still build into these programs.
golden=crates/makoto-core/tests/golden
count=0
listings=0
while read -r name digest; do
    limited "$tmp/core-check" validate "$golden/$name.core.json" > "$tmp/out" || {
        cat "$tmp/out" >&2; echo "check.sh: refused $name" >&2; exit 1; }
    test ! -s "$tmp/out"
    limited "$tmp/core-check" print "$golden/$name.core.json" > "$tmp/listing"
    head -1 "$tmp/listing" | grep '^package ' > /dev/null
    if [ -f $here/cases/listings/"$name".txt ]; then
        cmp "$tmp/listing" $here/cases/listings/"$name".txt || { echo "check.sh: another listing of $name" >&2; exit 1; }
        listings=$((listings+1))
    fi
    count=$((count+1))
done < "$golden/digests.txt"
test "$count $listings" = "8 7"

# Every rule, with the code and the text of its refusal.
limited "$tmp/core-cases" run $here/cases/samples.txt $here/cases/core.txt $here/cases/malformed.txt \
    $here/cases/profile_02.txt $here/cases/predicate_cycles.txt $here/cases/reject.txt \
    $here/cases/print.txt $here/cases/rules.txt

"$tmp/core-cases" emit $here/cases/samples.txt aggregates > "$tmp/colors.json"
"$tmp/core-check" validate "$tmp/colors.json"

# A function type is named by lower-case digits of its digest and no others.
test "$("$tmp/core-cases" name 0123456789abcdef0123)" = '{fn#0123456789abcdef}'
for digest in 0123456789ABCDEF 0123456789abcde; do
    if "$tmp/core-cases" name "$digest" > "$tmp/out" 2> /dev/null || [ -s "$tmp/out" ]; then
        echo "check.sh: a function type named by $digest" >&2; exit 1; fi
done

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
# Specification expressions may nest without a bound: `not`, `match` and `let`
# in turn, 3,000 levels. At the bottom stands the variable of the outermost
# `let`, or one that is not bound.
printf '%s\n' 'base deep' '(package deep)' '(spec main::value ((b bool)) bool (is b))' end > "$tmp/deep.txt"
"$tmp/core-cases" emit "$tmp/deep.txt" deep > "$tmp/flat.json"
for bottom in 2 5000; do
    awk -v bottom=$bottom '{
        at = index($0,"\"body\":{")+6
        b = substr($0,at+1); b = substr(b,1,index(b,"\"Bool\"}")+6)
        tail = substr(b,index(b,",\"span\":"))
        printf "%s", substr($0,1,at)
        for (i = 0; i < 3000; i++) {
            if (i%3 == 0) printf "{\"kind\":{\"Not\":"
            if (i%3 == 1) printf "{\"kind\":{\"Match\":[%s,[{\"body\":", b
            if (i%3 == 2) printf "{\"kind\":{\"Let\":[{\"id\":%d,\"name\":\"c\",\"range\":null,\"ty\":\"Bool\"},%s,", i, b
        }
        printf "{\"kind\":{\"Bound\":%d}%s", bottom, tail
        while (i-- > 0) {
            if (i%3 == 1) printf ",\"pattern\":{\"Bool\":true}},{\"body\":%s,\"pattern\":\"Wildcard\"}]]", b
            if (i%3 == 2) printf "]"
            printf "}%s", tail
        }
        print substr($0,at+1+length(b)) }' "$tmp/flat.json" > "$tmp/deep.json"
    if limited "$tmp/core-check" partial "$tmp/deep.json" > "$tmp/out" 2> "$tmp/err"; then accepted=yes; else accepted=no; fi
    case "$bottom $accepted $(cat "$tmp/out")" in
        "2 yes ") ;;
        '5000 no error[E0903]: internal compiler error: ill-formed Core: main::value: in `$5000`: bound variable $5000 is not in scope') ;;
        *) head -c 1000 "$tmp/out" "$tmp/err" >&2; echo "check.sh: wrong answer for 3,000 levels" >&2; exit 1 ;;
    esac
done
# The listing of the same expression.
awk 'BEGIN {
    printf "  = "
    for (i = 0; i < 3000; i++) { if (i%3 == 0) printf "!"; if (i%3 == 1) printf "(match b#0 { true => "; if (i%3 == 2) printf "(let c$%d: bool = b#0; ", i }
    printf "$5000"
    while (i-- > 0) { if (i%3 == 1) printf ", _ => b#0 })"; if (i%3 == 2) printf ")" }
    print "" }' > "$tmp/want"
limited "$tmp/core-check" print "$tmp/deep.json" | grep '^  = !(match ' > "$tmp/out"
cmp "$tmp/out" "$tmp/want"
# Slices of slices reach the rules at any depth.
for levels in 1000 5000; do
    awk -v levels=$levels '{ at = index($0,"\"ty\":")+4; open = ""; shut = ""
        for (i = 0; i < levels; i++) { open = open "{\"Slice\":"; shut = shut "}" }
        end = at+index(substr($0,at+1),"}")
        print substr($0,1,at) open substr($0,at+1,end-at) shut substr($0,end+1) }' "$golden/fill.core.json" > "$tmp/deep.json"
    if limited "$tmp/core-check" validate "$tmp/deep.json" > "$tmp/out" 2> "$tmp/err"; then
        echo "check.sh: accepted $levels slices of slices" >&2; exit 1; fi
    test "$(grep -c '^error\[E0901\] 1:363..364: internal compiler error: ill-formed Core: buffer::@example1: ' "$tmp/out")" = 1 || {
        echo "check.sh: wrong answer for $levels slices of slices" >&2; exit 1; }
done
# Aliases can nest a type as deep as the source has lines.
# cases/nested.core.json is what the reference compiler makes of
#     spec fn same(x: V0) -> bool { x == x }
#     fn main() {}
#     type V1 = u8;
#     type V0 = Map<V1, int>;
# and the sums are those of its output for longer chains of the same form, so
# it accepts all of these. Its stack overflows at 8,192 maps in the keys of
# one another, so the last two lines have no sum. That bound is our own.
while read -r levels sum open shut; do
    awk -v open="$open" -v shut="$shut" -v levels="$levels" '{
        for (i = 0; i < levels; i++) { a = a open; b = b shut }
        gsub(/[{]"MathMap":[[][{]"Int":"U8"[}],"MathInt"[]][}]/,a "{\"Int\":\"U8\"}" b); print }' $here/cases/nested.core.json > "$tmp/nested.json"
    test "$sum" = - || test "$(cksum < "$tmp/nested.json" | tr ' ' ,)" = "$sum" || {
        echo "check.sh: not the program of the reference: $levels levels of $open" >&2; exit 1; }
    if limited "$tmp/core-check" validate "$tmp/nested.json" > "$tmp/out" 2> "$tmp/err"; then accepted=yes; else accepted=no; fi
    case "$levels $accepted $(head -1 "$tmp/out")" in
        "$levels yes ") test "$levels" != 8193 ;;
        '8193 no error[E0901] 0:13..18: internal compiler error: ill-formed Core: main::same: local x#0: type `Map<u8, int>`: the keys of `Map` nest deeper than 8192 levels') ;;
        *) false ;;
    esac || { head -c 1000 "$tmp/out" "$tmp/err" >&2; echo "check.sh: wrong answer for $levels levels of $open" >&2; exit 1; }
done <<'EOF'
1 2652009182,2761 {"MathMap":[ ,"MathInt"]}
300 1580315620,24289 {"MathMap":[ ,"MathInt"]}
5000 2097408239,362689 {"MathMap":[ ,"MathInt"]}
5000 1511011560,362689 {"MathMap":["MathInt", ]}
3000 2007867009,74689 {"Seq": }
3000 389370885,74689 {"Vec": }
2000 237755819,68689 {"Option": }
3000 1604317324,74689 {"Box": }
8192 - {"MathMap":[ ,"MathInt"]}
8193 - {"MathMap":[ ,"MathInt"]}
EOF
# Blocks and proof steps nest as deep as the walk can follow without
# overflowing its stack: 600 calls, one for a block of `if` and two for a
# block of proof steps. The reference has no bound of its own. The compiler
# admits 64 levels in the source (E0129), which are at most 130 calls.
printf '%s\n' 'base deep' '(package deep)' '(fn main::f () () (do (return)))' end > "$tmp/deep.txt"
"$tmp/core-cases" emit "$tmp/deep.txt" deep > "$tmp/flat.json"
while read -r levels answer form open; do
    awk -v open="$open" -v form="$form" -v levels="$levels" '{
        at = index($0,"\"body\":[{\"kind\":{\"Return\"")+7
        span = substr($0,at); span = substr(span,index(span,"\"span\":")); span = substr(span,1,index(span,"}"))
        gsub(/@/,span,open)
        printf "%s", substr($0,1,at)
        for (i = 0; i < levels; i++) {
            if (form == "Ghost" && i == 0) printf "{\"kind\":{\"Ghost\":%s", substr(open,9); else printf "%s", open
        }
        while (i-- > 0) printf "]}}%s,\"site\":%d,%s}", (form == "Ghost" && i == 0) ? "}" : "", i, span
        rest = substr($0,at+1); sub(/"site":0/,"\"site\":" levels,rest)
        print "," rest }' "$tmp/flat.json" > "$tmp/deep.json"
    if limited "$tmp/core-check" partial "$tmp/deep.json" > "$tmp/out" 2> "$tmp/err"; then accepted=yes; else accepted=no; fi
    case "$answer $accepted $(cat "$tmp/out")" in
        "yes yes ") ;;
        'no no error[E0900]: internal compiler error: ill-formed Core: main::f: blocks, loops or proof steps nest too deep for the validator, which follows 600 calls') ;;
        *) head -c 1000 "$tmp/out" "$tmp/err" >&2; echo "check.sh: wrong answer for $levels levels of $form" >&2; exit 1 ;;
    esac
done <<'EOF'
599 yes If {"kind":{"If":{"cond":{"Const":{"Bool":true}},"else_block":[],"then_block":[
600 no If {"kind":{"If":{"cond":{"Const":{"Bool":true}},"else_block":[],"then_block":[
5000 no If {"kind":{"If":{"cond":{"Const":{"Bool":true}},"else_block":[],"then_block":[
299 yes Ghost {"kind":{"AssertBy":{"prop":{"kind":{"Bool":true},@,"ty":"Bool"},"steps":[
300 no Ghost {"kind":{"AssertBy":{"prop":{"kind":{"Bool":true},@,"ty":"Bool"},"steps":[
5000 no Ghost {"kind":{"AssertBy":{"prop":{"kind":{"Bool":true},@,"ty":"Bool"},"steps":[
EOF
echo '{}' > "$tmp/bad.json"
for mode in validate print; do
    if "$tmp/core-check" $mode "$tmp/bad.json" > "$tmp/out" 2> "$tmp/err"; then
        echo "check.sh: accepted an empty object" >&2; exit 1; fi
    test ! -s "$tmp/out"
done
echo "Core validator: 8 stored programs, 7 listings, every case"
