# Machine casts in contracts: a wrapping cast has a value for every integer,
# and a checked cast has an obligation that knows the branch it is in.
. "$here/lib.sh"
casts() { # CONTRACT [DOMAIN]
    note "$1${2:+ where $2}"
    rm -rf casts
    language=0.2.0 profile=makoto-linear/4
    package casts casts -
    language='' profile=
    file casts/src/main.mkt 'mod m;
fn main() {}'
    file casts/src/m.mkt 'pub fn low(x: u64) -> i8 { x as% i8 }'
    file casts/src/m.spec.mkt "pub fn low(x: u64) -> i8${2:+
    requires $2}
    ensures $1;

example low(255) == -1;
example low(255) != 0;"
    json --package casts prove
    brief every
    json --package casts test
    brief
}
wraps='result == (x as% i8) && result == (((u64::MAX + 1) * (u64::MAX + 1) + x) as% i8) && ((-257) as% u8) == 255'
casts "$wraps"
# With one number the contract is proved, so the interpreter evaluates it too.
casts "$wraps" 'x == 255'
for limit in 128 256; do casts "if x < $limit { result == (x as i8) } else { result == (x as% i8) }"; done
