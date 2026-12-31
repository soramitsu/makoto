# Contracts about integers without a limit: the bitwise operations, and
# numbers past 4096 bits. One changed literal, sign or operation opens the
# goal that it makes false, which a check with samples could miss.
. "$here/lib.sh"
. "$here/lib-objective.sh"

note 'Bitwise operations'
bits() { # DIRECTORY
    language=0.2.0 profile=makoto-linear/4
    package "$1" bits bits
    language='' profile=
    cat > "$1/src/bits.mkt" <<'END'
pub fn low(x: BigInt) -> BigInt ensures 0 <= result && result < 256 { x & 0xff }
pub fn floor(x: BigInt) -> BigInt ensures result * 1024 <= x && x < result * 1024 + 1024 { x >> 10 }
pub fn flip(x: BigInt) -> BigInt ensures result == -x - 1 { !x }
pub fn scale(x: BigUint) -> BigUint ensures result == x * 1606938044258990275541962092341162602522202993782792835301376 { x << 200 }
pub fn grow(x: BigUint, k: u32) -> BigUint ensures result >= x { x << k }
pub fn shrink(x: BigInt, k: u32) -> BigInt ensures x < 0 ==> x <= result && result < 0 { x >> k }
pub fn join(a: BigUint, b: BigUint) -> BigUint ensures a <= result && result <= a + b { a | b }
pub fn meet(a: BigUint, b: BigUint) -> BigUint ensures result <= a && result <= b { a & b }
pub fn differ(a: BigUint, b: BigUint) -> BigUint ensures result == a ^ b && result <= a + b { a ^ b }
END
}
# Every goal with its state, from a report that needs no release.
coverage() { # PACKAGE
    run --package "$1" proof-coverage --report "$work/report.json"
    must test -s report.json
    flat report.json | awk '
        match($1, /^\.obligations\[[0-9]+\]\./) { at = substr($1, 14, RLENGTH - 15); name = substr($1, RLENGTH + 1)
            if (name == "id") { id[at] = $2; goals++ } if (name == "replayed") replayed[at] = $2 }
        END { for (at in id) if (replayed[at] != "true") { print "open " id[at]; open++ } print goals " goals, " open + 0 " open" }' | sort | record 'the goals of the report'
    rm report.json
}
bits bits
coverage bits
while IFS='|' read -r from to; do
    rm -rf changed
    bits changed
    once changed/src/bits.mkt "$(echo "$from" | tr '@' '|')" "$(echo "$to" | tr '@' '|')"
    note "$(echo "$to" | tr @ '|')"
    coverage changed
done <<'END'
result < 256|result < 255
x < result * 1024 + 1024|x < result * 1024 + 1023
result == -x - 1|result == -x
{ x << 200 }|{ x << 201 }
ensures result >= x|ensures result > x
x < 0 ==> x <= result|x <= result
result <= a + b { a @ b }|result < a + b { a @ b }
result <= a && result <= b { a & b }|result <= a && result < b { a & b }
result == a ^ b && result <= a + b { a ^ b }|result == a @ b && result <= a + b { a ^ b }
END

note 'Numbers past 4096 bits'
less=$(literal c-1)
objective objective
json --package objective prove
brief
shorten
changed() { # FILE FUNCTION WHAT TEXT NEW_TEXT
    rm -rf changed
    objective changed
    once "changed/src/objective.$1" "$4" "$5"
    note "$2: $3"
    item changed "objective::$2"
    shorten
}
changed spec.mkt quadratic 'a minimum of 8' 'ensures result >= 7' 'ensures result >= 8'
changed spec.mkt quadratic 'the minimum elsewhere' "x == $c" "x == $less"
changed spec.mkt affine 'a larger minimum' "ensures result >= $(literal '5*a+3')" "ensures result >= $(literal '5*a+4')"
changed spec.mkt affine 'a smaller argument' 'requires x >= 5' 'requires x >= 4'
changed spec.mkt split 'the other sign' 'result.1 <= 0 &&' 'result.1 >= 0 &&'
changed spec.mkt split 'a smaller remainder' "result.1 > -$c" "result.1 > -$less"
changed spec.mkt digit 'one place more' 'x < place * 10' 'x <= place * 10'
changed mkt digit 'the remainder' 'x / place' 'x % place'
