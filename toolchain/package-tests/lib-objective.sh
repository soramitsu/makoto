# A library whose contracts have two literals past 4096 bits: a shift c and a
# coefficient a (profile makoto-linear/4-big-integers/1, kotowari/A3 section 5).
# shellcheck shell=sh
# shellcheck disable=SC2154
command -v bc > /dev/null || skip 'there is no bc'
export BC_LINE_LENGTH=0
literal() { echo "c=2^4096+17;a=2^4100-189;$1" | bc; }
c=$(literal c)
a=$(literal a)
objective() { # DIRECTORY
    version=0.1.0 language=0.2.0 profile=makoto-linear/4
    package "$1" objective objective
    version='' language='' profile=
    cat >> "$1/Kamotsu.toml" <<'END'

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
END
    cat > "$1/src/objective.spec.mkt" <<END
/// The squared distance from the shift, plus 7.
pub fn quadratic(x: BigInt) -> BigInt
    ensures result >= 7
    ensures x == $c ==> result == 7;
example quadratic($c) admits 7;
example quadratic($(literal c+1)) forbids 6;

pub fn affine(x: BigInt) -> BigInt
    requires x >= 5
    ensures result >= $(literal '5*a+3');
example affine(5) admits $(literal '5*a+3');
example affine(5) forbids $(literal '5*a+2');

/// Division truncates toward zero.
pub fn split(x: BigInt) -> (BigInt, BigInt)
    ensures result.0 * $c + result.1 == x
    ensures x <= 0 ==> result.1 <= 0 && result.1 > -$c;
example split(-$(literal c+1)) admits (-1, -1);
example split(5) forbids (1, 5);

/// The digit of x at a place, below the next place.
pub fn digit(x: BigUint, place: BigUint) -> BigUint
    requires place > 0 && x < place * 10
    ensures result < 10;
example digit($(literal 'c*9+1'), $c) admits 9;
example digit(5, 1) forbids 10;
END
    cat > "$1/src/objective.mkt" <<END
pub fn quadratic(x: BigInt) -> BigInt {
    (x - $c) * (x - $c) + 7
}

pub fn affine(x: BigInt) -> BigInt {
    $a * x + 3
}

pub fn split(x: BigInt) -> (BigInt, BigInt) {
    (x / $c, x % $c)
}

pub fn digit(x: BigUint, place: BigUint) -> BigUint {
    x / place
}
END
}
# Long numbers of the last step are shortened in the transcript.
shorten() {
    for end in out err; do
        sed -E 's/[0-9]{60,}/(a long number)/g' "$log/$step.$end" > "$log/short"
        mv "$log/short" "$log/$step.$end"
    done
}
