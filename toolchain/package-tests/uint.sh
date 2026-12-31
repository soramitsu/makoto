# std::uint against whole numbers, which bc computes, in the interpreter and
# in generated C, and its proofs with one step missing.
. "$here/lib.sh"
. "$here/lib-c.sh"
command -v bc > /dev/null || skip 'there is no bc'
export BC_LINE_LENGTH=0
values() { { echo "w=$1"; cat "$fixtures/models/uint.bc"; } | bc; }

note 'Every operation'
values 0 > operands
values 1 > expected
must test "$(wc -l < operands)" -eq $((14*4+6*3+73*6))
{
    cat "$fixtures/uint.mkt"
    awk 'BEGIN { print "fn main() uses io {" } { v[NR] = $1 }
        function u(at) { return "U256 { hi: " v[at] ", lo: " v[at + 1] " }" }
        END {
            for (at = 1; at <= 56; at += 4) print "    pair(" u(at) ", " u(at + 2) ");"
            print "    single(" u(45) ");"
            for (; at <= 74; at += 3) print "    words(" v[at] ", " v[at + 1] ", " v[at + 2] ");"
            for (; at <= NR; at += 6) print "    divide(" u(at) ", " u(at + 2) ", " u(at + 4) ");"
            print "}"
        }' operands
} | code every io
prints expected interpreter "$tool" --package every run
both every
for form in checked release; do
    alone every $form
    prints expected "$form C" ./every.$form
done
# The program that `build` leaves is the same C with the tools of the recipe.
json --package every build
brief
prints expected 'the built program' every/target/debug/every

note 'Without one step'
while IFS='|' read -r item from to; do
    copy "$root/std/uint" changed
    chmod -R u+w changed
    once changed/src/uint.mkt "$from" "$to"
    note "$to"
    item changed "uint::$item"
    rm -rf changed
done <<'END'
next_digit|if !high.1 && lt(twice, d)|if lt(twice, d)
divide_bits|while k < 128|while k < 127
divide_word|d.lo <= 18446744073709551615|d.lo <= 36893488147419103231
checked_div_u128|if a.hi >= d {|if a.hi > d {
widening_mul_u256|p01.hi, p10.hi)|p01.hi, 0)
checked_rem|Some(v) => Some(v.1)|Some(v) => Some(v.0)
END

note 'A caller that uses the meaning of the numbers'
code caller < "$fixtures/uint-caller.mkt"
run --package caller run
once caller/src/main.mkt '            v
' '            (v.1, v.0)
'
item caller main::share
