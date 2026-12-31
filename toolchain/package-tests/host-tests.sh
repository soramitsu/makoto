# `test --native`: examples with integers of 128 bits, and cases without a
# native harness, which the sanitizers skip and then refuse.
. "$here/lib.sh"
. "$here/lib-host.sh"
note 'Arguments and results of 128 bits'
new_host host io <<'END'
pub fn add_amount(a: u128, b: u128) -> (bool, u128) {
    if a > u128::MAX - b { (false, 0) } else { (true, a + b) }
}

pub fn half(a: u128) -> u128 {
    a / 2
}

pub fn pred(a: i128) -> i128 {
    a - 1
}

fn main() {}
END
sed -i.old '/^io = true$/d' host/Kamotsu.toml
rm host/Kamotsu.toml.old
policy host/Kotowari.toml
cat > host/src/main.spec.mkt <<'END'
pub fn add_amount(a: u128, b: u128) -> (bool, u128)
    ensures result.0 ==> result.1 as int == a as int + b as int
    ensures !result.0 ==> a as int + b as int > u128::MAX as int;

pub fn half(a: u128) -> u128
    ensures result as int * 2 <= a as int;

pub fn pred(a: i128) -> i128
    requires a > i128::MIN
    ensures result as int == a as int - 1;

example add_amount(u128::MAX, 1) == (false, 0);
example add_amount(18446744073709551615, 1) == (true, 18446744073709551616);
example add_amount(1, 2) != (false, 0);
example half(340282366920938463463374607431768211455) == 170141183460469231731687303715884105727;
example half(36893488147419103232) == 18446744073709551616;
example half(200000000000000000000000000000000000001) == 100000000000000000000000000000000000000;
example half(4) != 3;
example pred(170141183460469231731687303715884105727) == 170141183460469231731687303715884105726;
example pred(-9223372036854775808) == -9223372036854775809;
example pred(-170141183460469231731687303715884105727) == -170141183460469231731687303715884105728;
example pred(1) != 1;
END
# The records of the native mode that passed and did not skip their case.
agreed() { grep '"kind":"example"' "$log/$step.out" | grep '"mode":"native"' | grep '"passed":true' | grep -c '"skipped":false' || :; }
json --package host test --native
must test "$(agreed)" -eq "$(grep -c '^example ' host/src/main.spec.mkt)"
if grep -E '"K050[56]"' "$log/$step.out" >&2; then exit 1; fi
note "$(agreed) examples agree"
brief

note 'Two examples make a linear value'
new_host host io <<'END'
pub fn spend(t: Token) -> u8 {
    let Token { n } = t;
    n
}

pub fn add(a: u8, b: u8) -> u8 {
    a + b
}

#[test]
fn adds() {
    let x = add(2, 3);
    assert x == 5;
}

fn main() {}
END
cat > host/src/main.spec.mkt <<'END'
#[linear]
pub struct Token { pub n: u8 }

pub fn spend(t: Token) -> u8
    ensures result == t.n;

pub fn add(a: u8, b: u8) -> u8
    requires a < 100 && b < 100
    ensures result == a + b;

example spend(Token { n: 1 }) == 1;
example spend(Token { n: 2 }) != 1;
example add(1, 2) == 3;
example add(1, 2) != 4;
END
json --package host test --native
brief
json --package host test --native --sanitize
must test "$status" -ne 0
for mode in asan tsan; do
    grep "\"mode\":\"$mode\"" "$log/$step.out" | grep -E '"kind":"(test|example)"' | sed 's/,"schema":[^,}]*//' | record "what ran under $mode"
done
brief
