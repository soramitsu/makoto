# `verify` of a pinned release whose shipped sources are the ones of its source
# lock, but which the loader refuses, and `bundle verify` of the same sources.
. "$tests/lib.sh"
export KAMOTSU_JOBS=1
profile=makoto-linear/3
strictly() { edit "repos/$1/Kamotsu.toml" 'edition = "2027"' 'edition = "2027"
strict_dependencies = true'; }
repository leaf
package repos/leaf leaf word
file repos/leaf/src/word.mkt 'pub fn after(a: u8) -> u8 { a + 1 }'
file repos/leaf/src/word.spec.mkt 'pub fn after(a: u8) -> u8 requires a <= 200 ensures result == a + 1;
example after(1) == 2;
example after(1) != 3;'
commit leaf 0.1.0
repository low
package repos/low low low leaf=../leaf
file repos/low/src/low.mkt 'pub fn next(a: u8) -> u8 { word::after(a) }'
file repos/low/src/low.spec.mkt 'pub fn next(a: u8) -> u8 requires a <= 200 ensures result == a + 1;
example next(1) == 2;
example next(1) != 3;'
commit low 0.1.0
repository mid
package repos/mid mid mid low=../low
file repos/mid/src/mid.mkt 'pub fn second(a: u8) -> u8 { low::next(low::next(a)) }'
file repos/mid/src/mid.spec.mkt 'pub fn second(a: u8) -> u8 requires a <= 100 ensures result == a + 2;
example second(1) == 3;
example second(1) != 4;'
commit mid 0.1.0
repository app
package repos/app app - mid=../mid
file repos/app/src/main.mkt 'fn main() -> u8 { mid::second(11) }'
commit app 0.1.0
printf '[specification]\nreview_attestations = 0\n' > open.toml
mkdir empty control

# Fetch these versions in a directory, and give the digest of the source lock.
fetched() { # DIRECTORY NAME-VERSION ...
    into=$1
    shift
    catalog repos/sources.toml "$@"
    cd "$into"
    run fetch --catalog ../repos/sources.toml --root app
    cd ..
    lock=$(sed -n 's/.*(\(sha256:[0-9a-f]*\)).*/\1/p' "$log/$step.err" | head -1)
}
judged() {
    cd empty
    run verify ../ship/app.ofuda ../ship/app --policy ../open.toml --unreviewed
    json verify ../ship/app.ofuda ../ship/app --policy ../open.toml --unreviewed
    run bundle verify ../ship/app.sources
    json bundle verify ../ship/app.sources
    cd ..
}
# Ship other sources, and bind their lock in the certificate.
shipped() { # NAME-VERSION ...
    rm -rf next ship
    mkdir next
    fetched next "$@"
    if [ ! -f next/Kamotsu.sources.lock ]; then note 'These sources cannot be fetched'; return; fi
    cp -RL control/target/release ship
    rm -r ship/app.sources
    mkdir ship/app.sources
    cp -R next/Kamotsu.sources.lock next/objects ship/app.sources/
    LC_ALL=C sed "s/$bound/$lock/" control/target/release/app.ofuda > ship/app.ofuda
    judged
}

fetched control app-0.1.0 mid-0.1.0 low-0.1.0 leaf-0.1.0
bound=$lock
cd control
run build --release --unreviewed
cd ..
note 'A proof lock beside the shipped sources is not one of them'
cp -RL control/target/release ship
file ship/app.sources/Kamotsu.lock 'no lock'
judged
rm ship/app.sources/Kamotsu.lock
mkdir ship/app.sources/Kamotsu.lock
judged

# The first release again, with the object of leaf in $leaf.
whole() {
    rm -rf ship
    cp -RL control/target/release ship
    leaf=$(echo ship/app.sources/objects/*/src/word.mkt)
    leaf=${leaf%/src/word.mkt}
}
note 'A shipped file with another text, one that is missing and one too many'
whole
echo >> "$leaf/src/word.mkt"
judged
whole
rm "$leaf/src/word.mkt"
judged
whole
file "$leaf/src/more.mkt" 'fn more() {}'
judged
note 'A shipped object that is missing, one too many, and another lock'
whole
rm -r "$leaf"
judged
whole
cp -R "$leaf" "${leaf%/*}/0000000000000000000000000000000000000000000000000000000000000000"
judged
whole
echo >> ship/app.sources/Kamotsu.sources.lock
judged

note 'A source of the root that is no program text'
file repos/app/src/main.mkt 'fn main() -> u8 { mid::second(11 }'
commit app 0.1.1
shipped app-0.1.1 mid-0.1.0 low-0.1.0 leaf-0.1.0
note 'A dependency without its module'
rm repos/leaf/src/word.mkt
commit leaf 0.1.1
shipped app-0.1.0 mid-0.1.0 low-0.1.0 leaf-0.1.1
note 'A name of a module that no package has'
file repos/leaf/src/word.mkt 'pub fn after(a: u8) -> u8 { gone::after(a) }'
commit leaf 0.1.3
shipped app-0.1.0 mid-0.1.0 low-0.1.0 leaf-0.1.3
note 'A dependency with a wrong type, and a call of a function that is not there'
file repos/leaf/src/word.mkt 'pub fn after(a: u8) -> u8 { a == 1 }
fn other() -> u8 { nothing(1) }'
commit leaf 0.1.2
shipped app-0.1.0 mid-0.1.0 low-0.1.0 leaf-0.1.2
note 'Two strict packages, each with a dependency that it does not declare'
strictly mid
file repos/mid/src/mid.mkt 'pub fn second(a: u8) -> u8 { word::after(low::next(a)) }'
commit mid 0.1.1
strictly app
file repos/app/src/main.mkt 'fn main() -> u8 { mid::second(word::after(11)) }'
commit app 0.1.2
shipped app-0.1.2 mid-0.1.1 low-0.1.0 leaf-0.1.0
note 'One such package, and then a root that is no program text'
shipped app-0.1.1 mid-0.1.1 low-0.1.0 leaf-0.1.0
