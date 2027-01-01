# A public function whose outcome can only be one value needs no negative
# example. Its certificate says "singleton outcome", and a generic function
# is exempt when all its instances are. Releases of a program and a library.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/4 language=0.2.0
claims='pub enum One { One }
pub struct Pair { pub one: One, pub none: [u8; 0] }

pub fn quiet();
example quiet();

pub fn told() -> One;
example told() == One::One;

pub fn both() -> Pair;
example both() == Pair { one: One::One, none: [] };

pub fn shown(n: u8)
    requires n < 9;
example shown(3);

pub fn whole(x: &mut One);
example whole(One::One => One::One);

pub fn seen<T>(x: &T);
example seen(3u8);
example seen(true);'
bodies='pub fn quiet() {}
pub fn told() -> One { One::One }
pub fn both() -> Pair { Pair { one: One::One, none: [] } }
pub fn shown(n: u8) {}
pub fn whole(x: &mut One) { let _old = mem_replace(&mut x, One::One); }
pub fn seen<T>(x: &T) {}'
values='
pub fn value() -> u8
    ensures result == 7;
example value() == 7;
example value() != 8;

pub fn cleared(x: &mut u8)
    ensures x == 0;
example cleared(3 => 0);'
# The examples in a certificate, one function on each line.
examples() {
    sed -n 's/.*\("examples":\[.*\]\),"interfaces".*/\1/p' "$1" | sed 's/},{"exempt"/},\
{"exempt"/g' > ../examples
    show ../examples
}
each() { # PACKAGE
    cd "$1"
    run build --release --unreviewed
    if [ -f "target/release/$1.ofuda" ]; then
        examples "target/release/$1.ofuda"
        run verify "target/release/$1.ofuda" "target/release/$1" --unreviewed
        run build --release --unreviewed --locked
    fi
    cd ..
}
note 'A library, where no negative example is missing'
package word word word
file word/src/word.spec.mkt "$claims"
file word/src/word.mkt "$bodies"
each word
note 'A program, where the last function needs one'
package app app -
file app/src/main.spec.mkt "$claims
$values"
file app/src/main.mkt "$bodies
pub fn value() -> u8 { 7 }
pub fn cleared(x: &mut u8) { let _old = mem_replace(&mut x, 0u8); }

fn main() {
    let a = 1u8;
    let b = true;
    seen(&a);
    seen(&b);
    shown(value());
}"
each app
echo 'example cleared(3 => 1) forbids ();' >> app/src/main.spec.mkt
each app
