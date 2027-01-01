# `update` beside no compatibility certificate: the row of every package whose
# pin or version changes, and a root that applies only certified updates. The
# cases are those of the Rust tests (compat_labels) at revision ffcb95ce7.
# certified.sh and pairs.sh have certificates.
# shellcheck disable=SC2046
. "$tests/lib.sh"
. "$tests/orders.sh"
strict='[policy]
[updates]
require_certified = true'
# An editable root and a second package beside it.
project() { # DEPENDENCIES OF THE APP, DEPENDENCIES OF ../local
    # The dependencies are words without blanks.
    # shellcheck disable=SC2086
    { package app app app $1; package local local local $2; }
    cd app
}
preview() { json update "$@" $(reviewed $index) --preview; proposal=$(member proposal_digest); }
apply() { json update "$@" $(reviewed $index) --apply "$proposal"; }
human() { run update "$@" $(reviewed $index) --preview; }
# The names of the store, and whether what came to them is in the last record.
stored() { ls objects > "$work/stored"; }
gained() { # RECORD
    for object in $(ls objects | comm -13 "$work/stored" -); do
        if grep -qF "\"sha256\":\"$object\"" "$1"; then note 'The store gained an object of the proposal'
        else note 'The store gained another object'; fi
    done
}
# A control directory of one release, and the identity that `test --bounds`
# gives to its closure.
control() { # NAME VERSION
    mkdir -p "../controls/$1-$2"
    at=$(pwd)
    cd "../controls/$1-$2"
    json fetch --root "$1" --version "=$2" $(reviewed ../../up/index.toml)
    json test --bounds
    closure=$(member closure)
    cd "$at"
}
closes() { # PACKAGE FIELD
    control "$1" "$3"
    if grep -qF "\"$2\":\"$closure\"" "$record"; then note "$1 $3 is the closure of its row"; else note "$1 $3 is not the closure of its row"; fi
}

begin forced 'Two forced moves, one of them down, an introduction and a removal'
put a 1.0.0
put b 1.0.0
put b 1.1.0
put gone 1.0.0
put extra 1.0.0
offer a-1.0.0 b-1.0.0 b-1.1.0 gone-1.0.0 extra-1.0.0
project 'a@^1 b@^1 gone@^1' ''
json fetch $(reviewed $index)
put a 2.0.0
offer a-1.0.0 b-1.0.0 b-1.1.0 gone-1.0.0 extra-1.0.0 a-2.0.0
package . app app a@^2 b@~1.0.0 extra@^1
keep
preview
record=$log/$step.out
named v3
closes a from 1.0.0
closes a to 2.0.0
former=sha256:$(sed -n '/"kind":"update"/{ s/"applied":[a-z]*,//; s/"kind":"update",//; s/"proposal_digest":"[^"]*",//; s/"schema":"[^"]*",//
    s/"apply_allowed":[a-z]*,//; s/"require_certified":[a-z]*,//; s/"compatibility":\[[^]]*\],//; p; }' "$record" |
    { printf 'makoto.source.v1\0["makoto.source-update.v2",'; tr -d '\n'; printf ']'; } | sha)
json update $(reviewed $index) --apply "$former"
kept
human
apply
json fetch
run check

begin transition 'A release that becomes an editable package, and the way back'
put leaf 1.0.0
put x 1.0.0
offer leaf-1.0.0 x-1.0.0
project 'leaf@^1 x@^1' ''
json fetch $(reviewed $index)
version=1.0.0
package ../x x x
version=
package . app app leaf@^1 x=../x
human
preview
apply
run check
package . app app leaf@^1 x@^1
file Kotowari.toml "$strict"
keep
preview
human
apply
run update $(reviewed $index) --apply "$proposal"
kept
rm Kotowari.toml
apply
preview
apply
run check

begin catalog 'New commits of the same versions, and the policy of a root that moves'
put root 0.1.0 leaf=../leaf stable=../stable
for name in leaf stable extra; do put $name 0.1.0; done
from=../up/sources.toml
pinned() { catalog "$repos/sources.toml" root-0.1.0 leaf-0.1.0 stable-0.1.0 extra-0.1.0; }
moves() { json update "$@" --catalog $from --preview; proposal=$(member proposal_digest); }
moved() { json update "$@" --catalog $from --apply "$proposal"; }
written() { file "$repos/$1/$2" "$3"; commit "$1" 0.1.0; }
pinned
cd control
json fetch --catalog $from --root root
put leaf 0.1.0 extra=../extra
written leaf src/leaf.mkt '// edited'
written stable README 'an edit of the documentation'
pinned
moves stable leaf
run update stable leaf --catalog $from --preview
moved leaf stable
written root Kotowari.toml "$strict"
pinned
keep
moves root
moved root
run update root --catalog $from --apply "$proposal"
kept
note 'The root of the lock asks for certificates, and its new commit does not'
mkdir ../strict
cd ../strict
json fetch --catalog $from --root root
rm "$repos/root/Kotowari.toml"
commit root 0.1.0
written leaf src/leaf.mkt '// edited again'
pinned
keep
moves root
moved root
run update root --catalog $from --apply "$proposal"
moves leaf
moved leaf
kept

begin policy 'An editable root that asks for certificates'
for name in leaf other extra; do put $name 1.0.0; done
offer leaf-1.0.0 other-1.0.0 extra-1.0.0
project 'leaf@^1 other@^1 local=../local' ''
json fetch $(reviewed $index)
run prove
put leaf 1.1.0
put other 1.1.0
offer leaf-1.0.0 other-1.0.0 extra-1.0.0 leaf-1.1.0 other-1.1.0
stored
file Kotowari.toml '[policy]'
preview leaf
open=$proposal
file Kotowari.toml "$strict"
keep
preview leaf
record=$log/$step.out
named v3
human leaf
cp Kamotsu.lock ../proofs
apply leaf
gained "$record"
kept
if cmp -s Kamotsu.lock ../proofs; then note 'So is the lock of the proofs'; else note 'The lock of the proofs changed'; fi
proposal=$open
apply leaf
kept
note 'An introduction alone has no row'
package ../local local local extra@^1
preview
apply
note 'Another update comes between'
rm Kotowari.toml
preview leaf
open=$proposal
preview other
apply other
keep
proposal=$open
apply leaf
kept
note 'The table in other places, and the words of the command'
file Kotowari.toml '[updates]
require = true'
json update leaf $(reviewed $index) --preview
file ../verifier.toml '[updates]
require_certified = true'
json verify --unreviewed absent.ofuda absent --policy ../verifier.toml
run update leaf --preview --cert-dir
run fetch --cert-dir certificates
json explain K0012

begin controls 'A proposal of another control directory'
put leaf 1.0.0
put app 1.0.0 leaf@^1
file up/app/Kotowari.toml "$strict"
commit app 1.0.0
offer leaf-1.0.0 app-1.0.0
mkdir first second
for name in first second; do
    cd $name
    json fetch --root app --version =1.0.0 $(reviewed $index)
    cd ..
done
put leaf 1.1.0
offer leaf-1.0.0 app-1.0.0 leaf-1.1.0
cd first
preview leaf
record=$log/$step.out
cd ../second
stored
keep
apply leaf
gained "$record"
kept

begin help 'A certificate directory with the name help'
put leaf 1.0.0
put app 1.0.0 leaf@^1
offer leaf-1.0.0 app-1.0.0
mkdir bare dotted
for name in bare dotted; do
    cd $name
    json fetch --root app --version =1.0.0 $(reviewed $index)
    mkdir help
    cd ..
done
put leaf 1.1.0
offer leaf-1.0.0 app-1.0.0 leaf-1.1.0
cd bare
preview leaf --cert-dir help
cd ../dotted
preview leaf --cert-dir ./help
cd ../bare
apply leaf --cert-dir help
cd ../dotted
apply leaf --cert-dir ./help
if cmp -s $lock ../bare/$lock; then note 'Both have the same lock'; else note 'Each has another lock'; fi
run help
run -h
run --help
run update leaf --help

begin table 'A table that is not valid'
put leaf 1.0.0
offer leaf-1.0.0
project leaf@^1 ''
json fetch $(reviewed $index)
put leaf 1.1.0
offer leaf-1.0.0 leaf-1.1.0
keep
for line in 'future_key = true' 'require_certified = 1' '\377 = true'; do
    # The last line has an octal escape.
    # shellcheck disable=SC2059
    printf "[updates]\n$line\n" > Kotowari.toml
    json check
    json update leaf $(reviewed $index) --preview
    human leaf
    kept
done
