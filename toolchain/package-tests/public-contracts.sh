# The compiler wants a contract with a proved positive and a proved negative
# example for each public function, and no precondition for an entry.
. "$here/lib.sh"
note 'A public function without a contract, without examples, and with a weak one'
package contracts contracts -
printf '\n[capabilities]\nio = true\n' >> contracts/Kamotsu.toml
file contracts/src/main.mkt 'mod values;
fn main() uses io { print_str("ran"); }'
file contracts/src/values.mkt 'pub fn value() -> u8 { 7 }
fn private_value() -> u8 { 8 }
#[test]
pub fn smoke() { assert true; }'
cd contracts
json run
brief_err
json build --release --unreviewed --native-proofs
brief
must test ! -e target/kamotsu/staging
must test ! -e Kamotsu.lock
file src/values.spec.mkt 'pub fn value() -> u8 ensures result == 7;'
json check
brief
file src/values.spec.mkt 'pub fn value() -> u8 ensures true;
example value() == 7;
example value() != 8;'
json check
brief
file src/values.spec.mkt 'pub fn value() -> u8 ensures result == 7;
example value() == 7;
example value() != 8;'
file Kotowari.toml '[specification]
review_attestations = 1
[reproducibility]
rebuild = true'
run run
must test ! -e Kamotsu.lock
must test ! -e target/release
cd ..

# A package as `new` writes it, with a module beside main.
fresh() { # NAME MODULE CODE MAIN
    run new "$1"
    file "$1/src/main.mkt" "$4"
    file "$1/src/$2.mkt" "$3"
}
note 'A function with one possible outcome'
fresh singleton actions 'pub fn reset() {}' 'mod actions;
fn main() { actions::reset(); }'
file singleton/src/actions.spec.mkt 'pub fn reset();'
json --package singleton check
brief
file singleton/src/actions.spec.mkt 'pub fn reset();
example reset();'
json --package singleton check
brief

note 'Examples outside of the domain'
fresh example-inputs values 'pub fn value(x: u8) -> u8 { x }' 'mod values;
fn main() uses io { print_str("ran"); }'
grep -q '^io = true' example-inputs/Kamotsu.toml || printf '\n[capabilities]\nio = true\n' >> example-inputs/Kamotsu.toml
while IFS='|' read -r requires positive negative; do
    note "requires $requires, value($positive) and value($negative)"
    file example-inputs/src/values.spec.mkt "pub fn value(x: u8) -> u8 requires $requires ensures result == x;
example value($positive) == $positive;
example value($negative) != 2;"
    json --package example-inputs run
    brief_err
done <<'END'
false|1|1
x > 0|0|1
x > 0|1|0
END
file example-inputs/src/values.spec.mkt 'pub fn value(x: u8) -> u8 requires x > 0 ensures result == x;
example value(1) == 1;
example value(1) != 2;'
run --package example-inputs run

note 'Entries with a precondition or another result'
run new entry
entry() { # CODE [CONTRACT]
    file entry/src/main.mkt "$1"
    printf '%s' "${2:-}" > entry/src/main.spec.mkt
    json --package entry check
    brief
}
entry 'fn main() requires false { assert false; }'
entry 'fn main() { assert false; }' 'fn main() requires false;'
entry 'fn main() {}
#[test]
fn smoke() requires false { assert false; }'
entry 'fn main() -> int { 0 }'
entry 'fn main() {}
#[test]
fn smoke() -> u8 { 0 }'
