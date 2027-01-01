# Catalogs with patches for release and services exports, and the ones that
# are refused.
. "$tests/lib.sh"
profile=makoto-linear/3
publish one 1.0.0 one
catalog plain.toml one-1.0.0
digest=$(printf '%064d' 7)
patch() { # TABLE FILE DIGEST
    printf '[%s]\npatch = "%s"\npatch_sha256 = "%s"\nsha256 = "%s"\n' "$1" "$2" "$3" "$3"
}
try() { # NAME TEXT
    note "$1"
    { cat plain.toml; printf '%s\n' "$2"; } > repos/sources.toml
    mkdir "$1"
    cd "$1"
    run fetch --catalog ../repos/sources.toml --root one
    cd ..
}
try release "$(patch release.one one-1.patch "$digest")"
try services "$(patch services.one one-1.patch "$digest")"
try linked "[linked_services]
one = \"$digest\""
try release-without-pin "$(patch release.two two.patch "$digest")"
try services-without-pin "$(patch services.two two.patch "$digest")"
try linked-without-pin "[linked_services]
two = \"$digest\""
try linked-short '[linked_services]
one = "b"'
try linked-and-release "$(patch release.one one.patch "$digest")
[linked_services]
one = \"$digest\""
try parent "$(patch release.one ../one.patch "$digest")"
try hidden "$(patch release.one .patch "$digest")"
try short "$(patch release.one one.patch b)"
try other-table "$(patch other.one one.patch "$digest")"
try other-field "$(patch release.one one.patch "$digest")
note = \"\""
for table in release services; do
    good=$(patch $table.one one-1.patch "$digest")
    try $table-field "$good
patch_sha265 = \"\""
    try $table-missing "[$table.one]
patch = \"a.patch\""
    try $table-diff "$(patch $table.one one-1.diff "$digest")"
    try $table-upper "$(patch $table.one one-1.patch "$(printf '%064d' 0 | tr 0 A)")"
    try $table-linked "$good
[linked_services]
one = \"$digest\""
done
cp plain.toml kept.toml
sed 's/one/two/' kept.toml >> plain.toml
try both-tables "$(patch release.one one-1.patch "$digest")
$(patch services.one one-1.patch "$digest")
[linked_services]
two = \"$digest\""
mv kept.toml plain.toml
note 'Pins'
pin() { # NAME FROM TO
    edit plain.toml "$2" "$3"
    try "$1" ''
    edit plain.toml "$3" "$2"
}
pin plain-http https:// http://
pin with-user https:// https://user@
pin other-key 'revision =' 'commit ='
pin short-revision 'revision = "' 'revision = "0'
pin short-digest 'sha256 = "' 'sha256 = "0'
pin bad-name '[libraries.one]' '[libraries."One/x"]'
file sources.toml '[libraries]'
run fetch --catalog sources.toml --root one
json fetch --catalog sources.toml --root one
file sources.toml 'libraries = 1'
run fetch --catalog sources.toml --root one
bytes ff > sources.toml
run fetch --catalog sources.toml --root one
run fetch --catalog . --root one
ln -s plain.toml linked.toml
run fetch --catalog linked.toml --root one
note 'The catalog of this repository'
cp "$tests/../../../libraries/sources.toml" repository.toml
run fetch --catalog repository.toml --root nobody
note 'A checkout of another package, destinations that are not beside it, and a cycle'
from() { # NAME-VERSION ...
    catalog repos/sources.toml "$@"
    mkdir "from-$1"
    cd "from-$1"
    run fetch --catalog ../repos/sources.toml --root "${1%-*}"
    cd ..
}
publish two 1.0.0 two
edit repos/two/Kamotsu.toml 'name = "two"' 'name = "one"'
commit two 1.0.0
from two-1.0.0
turn=0
for path in ../c ../../one one ../one; do
    turn=$((turn+1))
    publish near 1.0.$turn near one=$path
    from near-1.0.$turn one-1.0.0
done
publish round 1.0.0 round trip=../trip
publish trip 1.0.0 trip round=../round
from round-1.0.0 trip-1.0.0
