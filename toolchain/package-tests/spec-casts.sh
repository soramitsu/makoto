# Machine casts in contracts: a wrapping cast has a value for every integer,
# and a checked cast has an obligation that knows the branch it is in.
. "$here/lib.sh"
casts() { # CONTRACT
    note "$1"
    made '(x: u64)' x 255 "$1"
}
made() { # PARAMETERS VALUE ARGUMENTS CONTRACT
    rm -rf casts
    language=0.2.0 profile=makoto-linear/4
    package casts casts -
    language='' profile=
    file casts/src/main.mkt 'mod m;
fn main() {}'
    file casts/src/m.mkt "pub fn low$1 -> i8 { $2 as% i8 }"
    file casts/src/m.spec.mkt "pub fn low$1 -> i8
    ensures $4;

example low($3) == -1;
example low($3) != 0;"
    json --package casts prove
    brief every
    json --package casts test
    brief
}
wraps='result == (x as% i8) && result == (((u64::MAX + 1) * (u64::MAX + 1) + x) as% i8) && ((-257) as% u8) == 255'
casts "$wraps"
# The interpreter evaluates a contract only when it is proved, which this one
# is when it has a number in the place of x.
closed='result == (255 as% i8) && result == (((u64::MAX + 1) * (u64::MAX + 1) + 255) as% i8) && ((-257) as% u8) == 255'
note "$closed"
made '()' 255u64 '' "$closed"
must test "$status" -eq 0
for limit in 128 256; do casts "if x < $limit { result == (x as i8) } else { result == (x as% i8) }"; done
