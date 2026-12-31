# BigInt and BigUint in the interpreter, in constants, in contracts that run
# and in generated C. bc computes the expected values, and an awk program
# those of the bitwise operations, see fixtures/models/big*.
. "$here/lib.sh"
. "$here/lib-c.sh"
command -v bc > /dev/null || skip 'there is no bc'
export BC_LINE_LENGTH=0
models=$fixtures/models
plain="$strict -O2"
checked="$strict -O1 $checks"

# Compare one program in the three forms of C.
natives() { # NAME EXPECTED
    both "$1"
    for choice in "release $plain" "checked $plain" "checked $checked"; do
        flags=${choice#* }
        alone "$1" "${choice%% *}"
        prints "$2" "${choice%% *} C with$(echo "$flags" | tr ' ' '\n' | grep -E '^-(O|fsan)' | tr '\n' ' ' | sed 's/^/ /; s/ $//')" "./$1.${choice%% *}"
    done
}
values() { { echo "n=$1"; echo "w=$2"; cat "$models/big.bc"; } | bc; }
for bits in 128 256 512 1024 4096 16384; do
    note "$bits bits"
    values $bits 0 > operands
    values $bits 1 | awk -f "$models/bits.awk" > bitwise
    { echo ibase=16; cat bitwise; } | bc > logic
    values $bits 2 > results
    must awk -v n=$bits -v source=source -v expected=expected -f "$models/big-values.awk" operands logic results
    must test "$(wc -l < expected)" -gt 1200
    code every io < source
    prints expected interpreter "$tool" --package every run
    natives every expected
done

note 'Conversions to a machine integer'
{ echo 'far=2^16384'; echo far; echo far+1; for bits in 8 16 32 64 128; do
    echo "-2^($bits-1)-1"; echo "-2^($bits-1)"; echo "2^($bits-1)-1"; echo "2^($bits-1)"; echo "2^$bits-1"; echo "2^$bits"
done; } | bc > limits
awk '
    function refused(type, from) { print type, "(" from "BigInt) as " type > "cases" }
    function kept(type, from) { printf "    print_bool(((%sBigInt) as %s) as BigInt == %s);\n", from, type, from > "defined" }
    NR == 1 { far = $1; next }
    NR == 2 {
        print "BigUint 0BigUint - 1BigUint" > "cases"
        print "BigUint " far "BigUint - " $1 "BigUint" > "cases"
        refused("BigUint", "-1"); refused("BigUint", "-" far)
        print "BigInt " far "BigInt / 0BigInt" > "cases"
        print "BigUint " far "BigUint % 0BigUint" > "cases"
        next
    }
    { limit[(NR - 3) % 6] = $1 }
    NR % 6 == 2 {
        bits = 8 * 2 ^ n++
        type = "i" bits
        refused(type, limit[0]); refused(type, limit[3]); refused(type, far); refused(type, "-" far)
        kept(type, limit[1]); kept(type, limit[2])
        type = "u" bits
        refused(type, "-1"); refused(type, limit[5]); refused(type, far); refused(type, "-" far)
        kept(type, "0"); kept(type, limit[4])
    }' limits
{ echo 'fn main() uses io {'; cat defined; echo '}'; } | code defined io
run --package defined run
emit defined checked
flags="$strict -O1"
alone defined checked
runs ./defined.checked
must cmp "$log/$step.out" "$log/$((step-1)).out"
must test "$(wc -l < defined)" -eq 20
must test "$(wc -l < cases)" -eq 46

note 'Operations without a value'
awk 'BEGIN { print "fn failing(k: u8)\n    requires false\n{\n    match k {" } { sub(/^[^ ]* /, ""); print "        " NR - 1 " => { let x = " $0 "; }" } END { print "        _ => {}\n    }\n}\nfn main() {}" }' cases | code failing
emit failing checked
link failing checked choose
number=0
while read -r type text; do
    execute "$log/failing" ./failing.checked $number
    case $text in *' / '*|*' % '*) expected=103 ;; *) expected=102 ;; esac
    note "$(echo "$text" | sed 's/[0-9]\{60,\}/2^16384/g'): status $status"
    [ "$status" = $expected ] || note "MISMATCH: it has to be $expected"
    number=$((number+1))
done < cases
awk '{ type = $1; sub(/^[^ ]* /, ""); print "const C" NR ": " type " = " $0 ";" } END { print "fn main() {}" }' cases | code constants
execute "$log/constants" "$makotoc" check constants
note "makotoc check ends with status $status and refuses $(grep -c '^error\[E0471\]: constant evaluation fails: ' "$log/constants.err") of $number constants"

note 'A long loop'
code loop io <<'END'
fn main() uses io {
    let step = (1BigInt << 2048) + 1;
    let mut x: BigInt = 0;
    for i in 0u32..2000000 { x = x + step; if i % 2 == 0 { x -= step; } }
    print_bool(x == step * 1000000);
}
END
emit loop release
# Two million sums of 264 bytes are more than 500 MiB.
flags=$plain
link loop release resident
runs ./loop.release

note 'The standard library'
# The program and its output for some sizes.
standard() { # BITS ...
    for bits do echo "x=-(2^$bits+3)"; echo x; echo 'x*x*x'; echo '-x'; done > script
    echo '(-2)^101' >> script
    bc < script > powers
    awk '
        { known[NR] = $1 }
        END {
            for (i = 0; 3 * i + 1 < NR; i++) {
                x = known[3 * i + 1]
                printf "    let x%d: BigInt = %s;\n", i, x > "body"
                n = split("pow(x%d, 3)|min(x%d, 5)|max(x%d, 5)", call, "|")
                for (k = 1; k <= n; k++) printf "    print_bigint(bigint::" call[k] "); println();\n", i > "body"
                printf "    show(bigint::abs(x%d));\n", i > "body"
                printf "%s\n%s\n5\n%s\ntrue\n", known[3 * i + 2], x, known[3 * i + 3] > "expected"
            }
            n = split("|none|007|7|-7|none|7 |none|0|0|:|none|/|none|1x2|none", text, "|")
            for (k = 1; k < n; k += 2) { printf "    parsed(b\"%s\");\n", text[k] > "body"; print text[k + 1] > "expected" }
            print "    print_bigint(bigint::pow(0, 0)); println();\n    print_bigint(bigint::pow(-2, 101)); println();\n    show(0);" > "body"
            printf "1\n%s\n0\ntrue\n", known[NR] > "expected"
        }' powers
    { cat <<'END'; cat body; echo '}'; } | code standard io alloc
use std::bigint;
// Print the digits, and whether they parse back to n.
fn show(n: BigUint) uses io, alloc {
    match bigint::to_decimal(n) {
        Ok(text) => {
            let same = match bigint::parse(&text) { Some(m) => m == n, None => false };
            print_bytes(&text); println();
            print_bool(same); println();
        }
        Err(_) => { print_str("allocation failed"); println(); }
    }
}
fn parsed(text: &[u8]) uses io {
    match bigint::parse(&text) {
        Some(n) => { print_biguint(n); println(); }
        None => { print_str("none"); println(); }
    }
}
fn main() uses io, alloc {
END
}
# The interpreter also evaluates the invariants of the loops over the digits.
standard 1 64 128 256 512
prints expected 'interpreter, 1 to 512 bits' "$tool" --package standard run
standard 1024 4096 16384
both standard
for form in release checked; do
    case $form in checked) flags="$strict -fsanitize=address,undefined" ;; esac
    alone standard $form
    prints expected "$form C, 1024 to 16384 bits" ./standard.$form
done
