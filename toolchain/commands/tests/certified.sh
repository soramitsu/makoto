# `update` beside compatibility certificates: the label of every changed
# package, and a root that applies only updates that are certified. The
# certificates come from `compat`, whose own cases are those of
# toolchain/driver/dr_compat_check.sh. The packages are those of the Rust
# command tests at revision 48cecfbf. See also labels.sh and pairs.sh.
. "$tests/lib.sh"
profile=makoto-linear/3 bare=yes
# A release of a library whose module is TEXT.
library() { # NAME TEXT
    publish "$1" 1.0.0 "$1"
    file "$repos/$1/src/$1.mkt" "$2"
    commit "$1" 1.0.0
}
sources() { catalog repos/sources.toml app-1.0.0 one-1.0.0 two-1.0.0 three-1.0.0; }
# What an update from the pins of now to those of the catalog would do.
preview() { json update "$@" --catalog ../repos/sources.toml --preview; proposal=$(member proposal_digest); }
apply() { json update "$@" --catalog ../repos/sources.toml --apply "$proposal"; }
compared() { json compat --from . --to ../candidate --subject "$1"; }

for name in one two three; do library "$name" 'pub struct Kept { pub n: u8 }'; done
publish app 1.0.0 app one=../one two=../two three=../three
file repos/app/Kotowari.toml '[updates]
require_certified = true'
commit app 1.0.0
sources
mkdir control candidate
cd control
run fetch --catalog ../repos/sources.toml --root app
cp Kamotsu.sources.lock ../first
cd ..
library one 'pub struct Kept { pub n: u8 }
pub struct Added { pub n: u8 }'
sources
cd candidate
run fetch --catalog ../repos/sources.toml --root app
cd ../control

note 'A package that only gains an item'
preview one
stale=$proposal
apply one
compared one
preview one
run update one --catalog ../repos/sources.toml --preview
fresh=$proposal
proposal=$stale
apply one
note 'Certificates in another directory, and none there'
run update one --catalog ../repos/sources.toml --preview --cert-dir ../absent
mv target/kamotsu/compat/v1 ../certificates
run update one --catalog ../repos/sources.toml --preview
preview one --cert-dir ../certificates
mv ../certificates target/kamotsu/compat/v1
if cmp -s ../first Kamotsu.sources.lock; then note 'The lock is that of before'; else note 'The lock changed'; fi
proposal=$fresh
apply one
show Kamotsu.sources.lock

note 'One package loses an item, and one has no certificate'
cd ..
library two 'pub struct Other { pub n: u8 }'
library three 'pub struct Kept { pub n: u8 }
pub struct Added { pub n: u8 }'
sources
rm -rf candidate
mkdir candidate
cd candidate
run fetch --catalog ../repos/sources.toml --root app
cd ../control
compared two
preview two three
run update two three --catalog ../repos/sources.toml --preview
apply two three
run update two three --catalog ../repos/sources.toml --apply "$proposal"
compared three
preview two three
apply two three
preview three
apply three
note 'A certificate that was changed is none'
for path in target/kamotsu/compat/v1/*/*/*/record.json; do
    chmod u+w "$path"
    edit "$path" incompatible compatible
done
run update two --catalog ../repos/sources.toml --preview
note 'A root that asks for nothing takes every label'
cd ..
rm repos/app/Kotowari.toml
commit app 1.0.0
sources
rm -rf control
mkdir control
cd control
run fetch --catalog ../repos/sources.toml --root app
cd ..
library two 'pub struct Kept { pub n: u8 }'
sources
rm -rf candidate
mkdir candidate
cd candidate
run fetch --catalog ../repos/sources.toml --root app
cd ../control
compared two
preview two
apply two
note 'A package that cannot be frozen has no label'
mv objects ../store
ln -s ../store objects
preview one
run update one --catalog ../repos/sources.toml --preview
cd ..
library one 'pub struct Kept { pub n: u16 }'
sources
cd control
preview one
run update one --catalog ../repos/sources.toml --preview
apply one
