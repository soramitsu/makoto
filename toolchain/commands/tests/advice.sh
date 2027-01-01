# An assertion in a closed test that makoto-linear/4 leaves open gets advice
# once, and with --classroom each class of goal gets a lesson once. A release
# has to say the same as the other commands. Helpers, and goals that are open
# for another reason, get no advice.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
closed() { # DIRECTORY PROFILE
    language=0.2.0 profile=$2
    package "$1" finite api
    file "$1/src/api.mkt" 'fn sample() -> u8 { 7 }
fn helper() { let z = sample(); assert z == 7; }

#[test]
fn first() { let x = sample(); assert x == 7; }

#[test]
fn second() {
    let y = sample();
    assert y == 7;
    assert y < 9;
    assert y < 8;
    helper();
}

fn claimed(n: u8) -> u8
    ensures result == n
{
    n / 1 + sample()
}'
}
every() {
    run check
    run build --release --unreviewed
    json build --release --unreviewed
    run build --release --unreviewed --locked
}
closed older makoto-linear/4
cd older
every
run --classroom check
run --classroom build --release --unreviewed
cd ..
note 'The manifest asks for the newer profile, and the lock holds the older one'
closed held makoto-linear/4
cd held
run prove
edit Kamotsu.toml makoto-linear/4 makoto-linear/5
every
cd ..
note 'The newer profile'
closed newer makoto-linear/5
cd newer
every
cd ..
note 'The sparse profile, with an open assertion that no profile proves'
closed none makoto-linear/3
cd none
every
cd ..
