# `check --strict-dependencies`, and what `check` refuses in a package that
# opted in. The graphs are those of the Rust tests for declared
# references at revision 48cecfbf.
. "$tests/lib.sh"
# A program when MODULE is -, and otherwise a library. NAME=public makes a
# dependency public. The sources are written separately.
write() { # NAME STRICT [DEPENDENCY ...]
    mkdir -p "$1/src"
    {
        printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2027"\n' "$1"
        [ "$2" = no ] || printf 'strict_dependencies = true\n'
        printf '[toolchain]\nmakoto = "0.1.0"\nproof_profile = "makoto-linear/3"\n'
        [ "$1" = a ] || printf '[library]\nmodules = ["%s"]\n' "$1"
        shift 2
        [ "$#" -eq 0 ] || printf '[dependencies]\n'
        for dep do
            case "$dep" in
                *=*) printf '%s = { path = "../%s", visibility = "%s" }\n' "${dep%%=*}" "${dep%%=*}" "${dep#*=}" ;;
                *) printf '%s = { path = "../%s" }\n' "$dep" "$dep" ;;
            esac
        done
    } > "$1/Kamotsu.toml"
}
begin() { cd "$work"; mkdir "$1"; cd "$1"; note "$2"; }
both() { run --package "$1" check --strict-dependencies; json --package "$1" check --strict-dependencies; }

begin mixed 'Opted-in and other packages in one graph'
write c no
file c/src/c.mkt 'pub struct S { pub v: u8 }
pub const K: u8 = 1;'
write b yes c=public
file b/src/b.mkt 'pub struct Bx { pub s: c::S }'
write e no c
file e/src/e.mkt 'pub struct Ex { pub s: c::S }'
write a no b e
file a/src/main.mkt 'fn main() -> u8 { let x = b::Bx { s: c::S { v: 1 } }; let y = e::Ex { s: c::S { v: x.s.v } }; y.s.v }'
json --package a check
both a
note 'Stored proof scripts are counted'
file a/proofs/main/one.proof x
file a/proofs/main/two.proof x
file e/proofs/e/one.proof x
both a
file a/proofs/three.proof x
run --package a check --strict-dependencies
rm -rf "${work:?}/mixed/a/proofs"
note 'No findings'
write a no b c
file a/src/main.mkt 'fn main() -> u8 { let x = b::Bx { s: c::S { v: 1 } }; x.s.v }'
both a
both c

begin shared 'A shared package counts once'
write e no
file e/src/e.mkt 'pub struct T { pub v: u8 }'
write c no e
file c/src/c.mkt 'pub fn get(t: e::T) -> u8 { t.v }'
write b no c
file b/src/b.mkt 'pub fn f() -> u8 { 1 }'
write d no c
file d/src/d.mkt 'pub fn g() -> u8 { 2 }'
write a no b d
file a/src/main.mkt 'fn main() -> u8 { if b::f() == 1 { d::g() } else { 0 } }'
both a

begin siblings 'Two packages that expose the same item'
write c no
file c/src/c.mkt 'pub struct S { pub v: u8 }
pub enum W { A, B }
pub const N: usize = 2;'
for name in b d; do
    write $name no c
    file $name/src/$name.mkt 'pub fn id() -> u8 { 1 }
pub fn get(s: c::S) -> u8 { s.v }'
done
write a no b d
file a/src/main.mkt 'fn main() -> u8 { if b::id() == 1 { d::id() } else { 0 } }'
both a
note 'The same packages with errors'
for name in b d; do file $name/src/$name.mkt 'pub fn id() -> u8 { true }'; done
both a

begin proof 'A proof that fails after the measurement'
write c no
file c/src/c.mkt 'pub struct S { pub v: u8 }'
write b no c
file b/src/b.mkt 'pub const ONE: u8 = 1;'
write a no b
file a/src/main.mkt 'fn f() -> u8 ensures result == 2 { 1 }
fn main() -> u8 { let s = c::S { v: b::ONE }; if s.v == 1 { f() } else { 0 } }'
both a

# The declarations of c are in its spec file, where spec files may name them.
base() {
    write c "$1"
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
}
for strict in no yes; do
    begin opted-$strict "The same graph with the opt-in: $strict"
    base $strict
    write b $strict c
    file b/src/b.mkt 'use c::W;
pub fn make() -> c::S { c::make() }
pub fn get() -> W { W::A }'
    write a $strict b
    file a/src/main.mkt 'fn main() -> u8 { let s: c::S = b::make(); s.v }'
    both a
done
json --package a check
run --package a check

begin names 'What names an item of a package that is not declared'
base no
write b no c
file b/src/b.mkt 'use c::W;
pub fn make() -> c::S { c::make() }
pub fn get() -> W { W::A }'
# The measurement without the opt-in, and the refusal with it.
named() { # CASE [DEPENDENCY ...]
    note "$1"
    shift
    write a no "$@"
    json --package a check --strict-dependencies
    write a yes "$@"
    run --package a check
}
main() { file a/src/main.mkt "$1"; }
write a no b
main 'use c::S;
fn main() -> u8 { let s: S = b::make(); s.v }'
named use b
named 'use of a declared package' b c
main 'mod c;
fn main() -> u8 { let s = b::make(); s.v }'
named 'mod item' b
main 'use c::W;
fn main() -> u8 { match b::get() { W::A => 1, W::B => 2 } }'
named pattern b
main 'fn main() -> u8 { let s = b::make(); s.v }'
named 'field of an inferred type' b
main 'mod m;
fn main() -> u8 { m::f() }'
file a/src/m.mkt 'pub fn f() -> u8 { 1 }'
file a/src/m.spec.mkt 'pub fn f() -> u8 ensures result == c::K;'
named 'spec file' b
named 'spec file and a private dependency' b c
named 'spec file and a public dependency' b c=public
rm -f "${work:?}/names/a/src/m.spec.mkt"
file a/src/m.proof.mkt 'lemma l() ensures c::one() == 1 {}'
named 'proof file' b

begin surface 'What the public surface of a package exposes'
base no
exposed() { # CASE FILE TEXT [DEPENDENCY ...]
    note "$1"
    what=$2 text=$3
    shift 3
    [ "$#" -gt 0 ] || set -- c
    mkdir -p b/src
    rm -f "${work:?}/surface/b/src/b.mkt" "${work:?}/surface/b/src/b.spec.mkt" "${work:?}/surface/b/src/b.proof.mkt"
    file b/src/b.mkt 'pub fn id() -> u8 { 1 }'
    file "b/src/$what" "$text"
    write b no "$@"
    json --package b check --strict-dependencies
    write b yes "$@"
    run --package b check
}
exposed 'pub signature' b.mkt 'pub fn get(s: c::S) -> u8 { s.v }'
exposed 'private alias' b.mkt 'type Wire = c::S;
pub fn get(s: Wire) -> u8 { s.v }'
exposed 'private field of a pub struct' b.mkt 'pub struct P { s: c::S }'
exposed 'array length' b.mkt 'pub fn get(a: [u8; c::N]) -> u8 { a[0] }'
exposed 'pub constant initializer' b.mkt 'pub const M: usize = c::N + 1;'
exposed 'unfoldable pub spec fn' b.mkt 'pub spec fn g() -> int { c::one() }'
exposed 'requires clause' b.mkt 'pub fn get(x: u8) -> u8 requires c::ok(x) { x }'
exposed 'example in the spec file' b.spec.mkt 'example c::k() == 1;'
exposed 'unused use in the spec file' b.spec.mkt 'use c::S;'
exposed 'public lemma statement' b.proof.mkt 'pub lemma l(s: c::S) ensures s.v == s.v {}'
write r no
file r/src/r.mkt 'pub struct Token { pub v: u8 }'
write q no r
file q/src/q.mkt 'pub type Wire = r::Token;'
exposed 'a private alias of the alias of another package' b.mkt 'type Local = q::Wire;
pub fn get(x: Local) -> u8 { x.v }' q r

note 'An alias of another package and what it denotes: both owners must be public'
alias() { # NAME.mkt TEXT DEPENDENCY ...
    file "p/src/$1" "$2"
    shift 2
    note "$*"
    write p yes "$@"
    run --package p check
}
for owners in q 'q r' 'q r=public' q=public 'q=public r=public'; do
    # The names have no blanks.
    # shellcheck disable=SC2086
    alias p.mkt 'pub type Packet = q::Wire;' $owners
done
alias p.mkt 'pub fn get(x: q::Wire) -> u8 { x.v }' q
note 'What is not in the public surface'
exposed 'private function' b.mkt 'fn helper(s: c::S) -> u8 { s.v }
pub fn id() -> u8 { 1 }'
exposed 'executable body' b.mkt 'pub fn get() -> u8 { let s: c::S = c::make(); s.v }'
exposed 'lemma proof steps' b.proof.mkt 'pub lemma l() { assert c::one() == 1; }'
exposed 'implementation example' b.mkt 'pub fn id() -> u8 { 1 }
example c::k() == 1;'

begin program 'The modules of a program are its public surface'
base no
file a/src/main.mkt 'mod m;
fn main() -> u8 { m::f(c::make()) }'
file a/src/m.mkt 'pub fn f(s: c::S) -> u8 { s.v }'
for edge in c c=public; do
    write a yes $edge
    run --package a check
done

begin consumer 'A library that opted in below a program that did not'
write c no
file c/src/c.mkt 'pub struct S { pub v: u8 }
pub const K: u8 = 1;'
write b no c
file b/src/b.mkt 'pub const ONE: u8 = 1;'
write l yes b
file l/src/l.mkt 'pub const L: u8 = 3;
fn helper() -> u8 { let s = c::S { v: b::ONE }; s.v }'
write a no l
file a/src/main.mkt 'fn main() -> u8 { l::L }'
run --package l check
for words in check run build test prove 'build --release --unreviewed'; do
    # shellcheck disable=SC2086
    json --package a $words
done
write l yes b c
run --package a check
run --package a run

begin unread 'Graphs that cannot be read'
write c no
file c/src/c.mkt 'pub struct S { pub v: u8 }'
write b no c=public
file b/src/b.mkt 'pub fn id() -> u8 { 1 }'
both b
write b yes c=open
both b
run --package b check
write b yes c
edit b/Kamotsu.toml 'strict_dependencies = true' 'strict_dependencies = "yes"'
run --package b check
write b no absent
both b
run --package nowhere check --strict-dependencies

begin library 'A source library that no program compiles'
write c no
file c/src/c.mkt 'pub fn one() -> u8 { 1 }'
file c/src/c.spec.mkt 'pub fn one() -> u8 ensures result == 1;
example one() == 1;
example one() != 2;'
both c

note 'An approval for the check, a replacement and wrong arguments'
write a no c
file a/src/main.mkt 'fn main() -> u8 { c::one() }'
json --package a plan --resolve-tools
expected=$(approval check)
if [ -n "$expected" ]; then
    run --package a check --strict-dependencies --expect-plan "$expected"
fi
run --package a check --strict-dependencies --expect-plan "sha256:$(printf '%064d' 0)"
mkdir other
cp -R c/. other
file other/src/c.mkt 'pub fn one() -> u8 { 1 }
pub struct T { pub v: u8 }'
run --package a check --strict-dependencies --replace c=other
json --package a check --strict-dependencies --replace c=other
run --package a check --strict-dependencies --replace c=nowhere
run --package a check --strict
run --package a check --strict-dependencies --strict-dependencies
run --package a check --strict-dependencies extra

begin deep 'A public name that reaches the other package through many aliases'
write c no
file c/src/c.mkt 'pub struct S { pub v: u8 }'
write b no c
awk 'BEGIN { print "pub type T0 = T1;"
    for (i = 1; i < 60; i++) print "type T" i " = T" i + 1 ";"
    print "type T60 = c::S;" }' > b/src/b.mkt
write a no b
file a/src/main.mkt 'fn main() {}'
both b

begin long 'The same through 12,000 aliases'
# Every alias stands behind the one that it names. The transcript has the
# number of the names b::T0, b::T1 and so on that follow each other in order.
last=12000
counted() {
    for path in "$log/$step.out" "$log/$step.err"; do
        awk '# The names from FROM on, or 0 when one is not in its place.
        function names(from, n, mark,    i) { for (i = from; i < n; i++) if (part[i] != mark "b::T" i - 1 mark) return 0; return n - from }
        {
            n = split($0, part, " → ")
            if (n > 100 && (count = names(2, n, ""))) $0 = part[1] " → (" count " names) → " part[n]
            if (at = index($0, "\"route\":[")) {
                head = substr($0, 1, at + 8)
                rest = substr($0, at + 9)
                end = index(rest, "]")
                n = split(substr(rest, 1, end - 1), part, ",")
                if (count = names(1, n, "\"")) $0 = head "(" count " names)," part[n] substr(rest, end)
            }
            print
        }' "$path" > "$log/counted"
        cp "$log/counted" "$path"
    done
}
write c no
file c/src/c.mkt 'pub struct S { pub v: u8 }'
write b no c
awk -v last="$last" 'BEGIN { print "type T" last " = c::S;"
    for (i = last - 1; i > 0; i--) print "type T" i " = T" i + 1 ";"
    print "pub type T0 = T1;" }' > b/src/b.mkt
run --package b check --strict-dependencies
counted
json --package b check --strict-dependencies
counted
note 'The package opted in'
edit b/Kamotsu.toml 'edition = "2027"' 'edition = "2027"
strict_dependencies = true'
run --package b check
counted
note 'Each of 9,000 aliases before the one that it names'
last=9000
write b no c
awk -v last="$last" 'BEGIN { print "pub type T0 = T1;"
    for (i = 1; i < last; i++) print "type T" i " = T" i + 1 ";"
    print "type T" last " = c::S;" }' > b/src/b.mkt
run --package b check --strict-dependencies
counted
json --package b check --strict-dependencies
counted
