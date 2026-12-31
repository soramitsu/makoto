# What a package that opted in may name and expose (kotowari/05 section 3.2),
# and what does not change for the others. toolchain/commands/tests/strict.sh
# has the refusals and the measurement of the same graphs.
. "$here/lib.sh"
write() { # NAME STRICT [DEPENDENCY ...]
    strict_name=$1 strict_module=$1 strict_choice=$2
    [ "$1" != a ] || strict_module=-
    shift 2
    strict_out=
    mkdir -p "$strict_name/src"
    {
        printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2027"\n' "$strict_name"
        [ "$strict_choice" = no ] || printf 'strict_dependencies = true\n'
        printf '[toolchain]\nmakoto = "0.1.0"\n'
        [ "$strict_module" = - ] || printf '[library]\nmodules = ["%s"]\n' "$strict_module"
        [ "$#" = 0 ] || printf '[dependencies]\n'
        for strict_dep do
            case $strict_dep in *=*) strict_out=", visibility = \"${strict_dep#*=}\"" ;; *) strict_out= ;; esac
            printf '%s = { path = "../%s"%s }\n' "${strict_dep%%=*}" "${strict_dep%%=*}" "$strict_out"
        done
    } > "$strict_name/Kamotsu.toml"
}
# `check` has nothing to say about dependencies. The functions of these
# packages have no examples, which the specification policy refuses later.
allowed() { # NAME STRICT [DEPENDENCY ...]
    write "$@"
    "$tool" --message-format json --package "$1" check > "$log/allowed" 2> "$log/allowed.err" || :
    must grep -q '"kind":"diagnostic"\|"kind":"check"' "$log/allowed"
    if grep -E '"code":"K000[89]"' "$log/allowed" >&2; then echo "$0: refused: $what: $*" >&2; exit 1; fi
    note "$what: $* has $(sed -n 's/^{.*"code":"\([A-Z][0-9]*\)".*"severity":"error".*/\1/p' "$log/allowed" | sort | uniq -c | tr -s ' \n' ' ')"
}
write c no
file c/src/c.mkt 'pub fn make() -> S { S { v: 1 } }
pub fn k() -> u8 { 1 }'
file c/src/c.spec.mkt 'pub struct S { pub v: u8 }
pub enum W { A, B }
pub const N: usize = 2;
pub const K: u8 = 1;
pub spec fn one() -> int { 1 }
pub spec fn ok(x: u8) -> bool { x < 10 }
pub fn make() -> S ensures result.v == 1;
pub fn k() -> u8 ensures result == 1;'

note 'A name of a package that is declared, or in a package that did not opt in'
write b no c
file b/src/b.mkt 'use c::W;
pub fn make() -> c::S { c::make() }
pub fn get() -> W { W::A }'
named() { # WHAT MAIN [DEPENDENCY]
    what=$1
    file a/src/main.mkt "$2"
    allowed a yes b "${3:-c}"
    allowed a no b
}
named use 'use c::S;
fn main() -> u8 { let s: S = b::make(); s.v }'
named 'a qualified path' 'fn main() -> u8 { let s: c::S = b::make(); s.v }'
named 'a mod item' 'mod c;
fn main() -> u8 { let s = b::make(); s.v }'
named 'a pattern' 'use c::W;
fn main() -> u8 { match b::get() { W::A => 1, W::B => 2 } }'
file a/src/m.mkt 'pub fn f() -> u8 { 1 }'
main='mod m;
fn main() -> u8 { m::f() }'
file a/src/m.spec.mkt 'pub fn f() -> u8 ensures result == c::K;'
named 'a spec file' "$main" c=public
rm a/src/m.spec.mkt
file a/src/m.proof.mkt 'lemma l() ensures c::one() == 1 {}'
named 'a proof file' "$main"

note 'What a package exposes of a public dependency, or without the opt-in'
exposed() { # WHAT FILE TEXT
    what=$1
    rm -f b/src/*
    file b/src/b.mkt 'pub fn id() -> u8 { 1 }'
    file "b/src/$2" "$3"
    allowed b yes c=public
    allowed b no c
}
exposed 'a public signature' b.mkt 'pub fn get(s: c::S) -> u8 { s.v }'
exposed 'a private alias' b.mkt 'type Wire = c::S;
pub fn get(s: Wire) -> u8 { s.v }'
exposed 'a private field' b.mkt 'pub struct P { s: c::S }'
exposed 'the length of an array' b.mkt 'pub fn get(a: [u8; c::N]) -> u8 { a[0] }'
exposed 'a constant' b.mkt 'pub const M: usize = c::N + 1;'
exposed 'a spec function' b.mkt 'pub spec fn g() -> int { c::one() }'
exposed 'a requires clause' b.mkt 'pub fn get(x: u8) -> u8 requires c::ok(x) { x }'
exposed 'an example in the spec file' b.spec.mkt 'example c::k() == 1;'
exposed 'an unused use in the spec file' b.spec.mkt 'use c::S;'
exposed 'the statement of a lemma' b.proof.mkt 'pub lemma l(s: c::S) ensures s.v == s.v {}'

note 'An alias of the alias of another package'
write r no
file r/src/r.mkt 'pub struct Token { pub v: u8 }'
write q no r
file q/src/q.mkt 'pub type Wire = r::Token;'
rm -f b/src/*
file b/src/b.mkt 'type Local = q::Wire;
pub fn get(x: Local) -> u8 { x.v }'
write b yes q=public r
run --package b check
what='both owners are public'
allowed b yes q=public r=public

note 'The measurement and the refusal name the same places'
# The code and the place of every record or diagnostic of the last step.
places() {
    awk 'function of(name) { return match(place, "\"" name "\":[^,}]*") ? substr(place, RSTART + length(name) + 3, RLENGTH - length(name) - 3) : "" }
        { code = ""; sub(/"labels":\[.*\],"location"/, "\"location\"") }
        /"kind":"undeclared-reference"/ { code = "K0008" }
        /"kind":"private-exposure"/ { code = "K0009" }
        /"kind":"diagnostic"/ && match($0, /"code":"[^"]*"/) { code = substr($0, RSTART + 8, RLENGTH - 9) }
        code && match($0, /"location":\{[^}]*\}/) { place = substr($0, RSTART, RLENGTH); print code, of("file"), of("line"), of("column") }' "$log/$step.out" | sort
}
for choice in no yes; do
    write c $choice
    write b $choice c
    rm -f b/src/* a/src/*
    file b/src/b.mkt 'use c::S;
pub fn make() -> S { c::make() }
pub fn other(s: c::S) -> u8 { s.v }'
    write a $choice b
    file a/src/main.mkt 'use c::S;
fn main() -> u8 { let s: c::S = b::make(); b::other(s) }'
    run --package a check --strict-dependencies
    json --package a check --strict-dependencies
    places > "measured.$choice"
done
must test "$(wc -l < measured.no)" -eq 2
must cmp measured.no measured.yes
json --package a check
places > diagnosed
brief
must cmp measured.no diagnosed

note 'Packages of this repository that did not opt in'
# Their Core, their sources and their interfaces are those of the compiler
# before the rule.
for name in transfer search ledger codec; do
    copy "$root/examples/$name" "$name"
    chmod -R u+w "$name"
    json --package "$name" check
    must grep -q '"kind":"check"' "$log/$step.out"
    brief
    run --package "$name" review
done
