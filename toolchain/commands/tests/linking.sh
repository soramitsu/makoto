# What a package links besides its own modules: the standard library, which
# only a 0.2 package has, and the items of its dependencies. The programs are
# those of crates/kamotsu/src/package.rs and package/local.rs.
. "$tests/lib.sh"
language=0.2.0 profile=makoto-linear/4
package app app -
# `run` tells how many files were linked, and proves nothing.
both() { run --package app run; json --package app run; }
main() { file app/src/main.mkt "$1"; both; }

note 'Modules of the standard library that a program names'
main 'use std::{string, /* other */ cmp,};
fn main() {}'
main '// use std::{nothing, cmp};
fn main() { let _s = b"std::nothing"; } /* std::nothing */'
main 'use std /* comment */ :: cmp;
fn main() { let _x = cmp::Ordering::Less; }'
main 'use std::nothing;
fn main() {}'
main 'use std::intrinsics;
fn main() {}'
main 'use std::collections::HashMap;
fn main() {}'
main 'use std::cmp::{env, other};
fn main() {}'

note 'Derived comparisons link the checked library'
main '#[derive(Copy, Clone, Eq)]
struct P { x: u8 }
fn main() -> u8 { let a = P { x: 1 }; let b = a.clone(); if a.eq(&b) { 0 } else { 1 } }'
main '#[derive(Copy)]
struct P { x: u8 }
// #[derive(Clone)]
fn main() { let _s = b"#[derive(Eq)]"; }'

note 'Qualified names, imports and private items'
file app/src/main.spec.mkt 'use std::cmp::Ordering;'
main 'use std::cmp; use std::cmp::Ordering;
fn other(x: std::cmp::Ordering) -> cmp::Ordering { x }
fn main() { let x: Ordering = Ordering::Less; let _y = other(x); let _z = std::cmp::Ordering::Equal; }'
rm app/src/main.spec.mkt
main 'use std::cmp; use std::cmp;
fn main() {}'
main 'use std::cmp::NOTHING;
fn main() {}'
main 'fn main() -> u8 { std::cmp::NOTHING }'

note 'Traits and types of another package'
main 'use std::cmp::Eq; use std::string::String;
impl Eq for String { fn eq(&self, other: &String) -> bool { true } }
fn main() {}'
package lib lib lib
file lib/src/lib.mkt 'pub trait Marker {}
pub struct Key { pub x: u8 }
const PRIVATE: u8 = 1;
pub type Word = u64;'
package app app - lib=../lib
main 'use lib::Marker; use lib::Key;
impl Marker for Key {}
fn main() {}'
main 'use lib::Marker;
struct Key { x: u8 }
impl Marker for Key {}
fn main() {}'
main 'use lib::Key;
trait Marker {}
impl Marker for Key {}
fn main() {}'
main 'use lib::PRIVATE;
fn main() {}'
main 'fn main() -> u8 { lib::PRIVATE }'
main 'use lib::Word;
fn main() { let _x: Word = 1; }'

note 'A module of the package is not one of the standard library'
package app app -
file app/src/cmp.mkt 'pub fn max(a: u64, b: u64) -> u64 { if a < b { b } else { a } }'
main 'mod cmp; use std::cmp::max;
fn main() { let _x = max(1, 2); }'
main 'mod cmp;
fn main() { let _x = std::cmp::Ordering::Less; let _y = cmp::max(1, 2); }'
rm app/src/cmp.mkt
file app/src/cmp.proof.mkt ''
main 'use std::cmp;
fn main() {}'
rm app/src/cmp.proof.mkt

note 'Packages that are named std'
package std std cmp
package app app - std=../std
main 'fn main() {}'
package mid mid mid std=../std
package app app - mid=../mid
main 'fn main() {}'
language=0.1.0 profile=makoto-linear/3
package std std word
package app app - std=../std
main 'fn main() { let _x = std::word::value(); }'
package app app -
main 'use std::cmp;
fn main() {}'

note 'Wide integers, and goals under the rules of each language'
for pair in '0.1.0 makoto-linear/3' '0.2.0 makoto-linear/4'; do
    # shellcheck disable=SC2086
    set -- $pair
    language=$1 profile=$2
    package app app -
    file app/src/m.mkt 'pub fn f(a: u128) -> u128 { a }'
    main 'mod m;
fn main() {}'
    file app/src/m.mkt 'pub fn f(a: [u8; 4], i: usize) -> u8
    requires i < 4
{
    a[i]
}'
    run --package app proof-coverage --report "$work/coverage.json"
    show "$work/coverage.json"
done

note 'A capability that the manifest does not give'
printf '\n[capabilities]\nio = true\n' >> app/Kamotsu.toml
file app/src/m.mkt 'pub fn f() uses io { println(); }'
main 'mod m;
fn main() uses io { m::f(); }'
package app app -
main 'mod m;
fn main() uses io { m::f(); }'
