# Reviews of methods and of traits: the body of a method can change and its
# contract cannot, and a trait has to be declared in the contract file.
. "$here/lib-review.sh"
library rate
once rate/Kamotsu.toml 0.1.0 0.2.0
cat > rate/src/api.spec.mkt << 'END'
pub struct Rate { pub n: u8 }
impl Rate { pub fn value(&self) -> u8 ensures result == self.n; }
example Rate::value(Rate { n: 7 }) == 7;
example Rate::value(Rate { n: 7 }) != 8;
END
echo 'impl Rate { pub fn value(&self) -> u8 { self.n } }' > rate/src/api.mkt
review rate
original=$pin
json --package rate check --expect-review "$original"
brief
once rate/src/api.mkt '{ self.n }' '{ let n = self.n; n }'
review rate
must test "$pin" = "$original"
once rate/src/api.spec.mkt 'result == self.n' 'result <= self.n'
review rate
must test "$pin" != "$original"
json --package rate check --expect-review "$original"
brief

note 'A trait beside its implementation, and in the contract file'
library amount
once amount/Kamotsu.toml 0.1.0 0.2.0
declaration='pub trait Amount { fn read(&self) -> u8 ensures result == 7; }'
code='pub fn value() -> u8 { 7 }
impl Amount for u8 { fn read(&self) -> u8 { 7 } }'
printf '%s\n%s\n' "$declaration" "$code" > amount/src/api.mkt
json --package amount review
brief
printf '%s\n' "$code" > amount/src/api.mkt
{ printf '%s\n' "$declaration"; cat amount/src/api.spec.mkt; } > spec
cp spec amount/src/api.spec.mkt
review amount
original=$pin
once amount/src/api.spec.mkt 'read(&self) -> u8 ensures result == 7' 'read(&self) -> u8 ensures result <= 7'
review amount
must test "$pin" != "$original"
