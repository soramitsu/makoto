# `update` after the declarations of an editable root have changed.
# shellcheck disable=SC2046
. "$tests/lib.sh"
bare=yes
profile=makoto-linear/3
index=$repos/index.toml
project() { # NAME, DEPENDENCIES OF THE APP, DEPENDENCIES OF ../local
    mkdir "$work/$1"
    cd "$work/$1"
    # The dependencies are words without blanks.
    # shellcheck disable=SC2086
    { package app app app $2; package local local local $3; }
    cd app
}
preview() { json update "$@" $(reviewed "$index") --preview; proposal=$(member proposal_digest); }
apply() { json update "$@" $(reviewed "$index") --apply "$proposal"; run check; }
for name in a c leaf gone x; do publish $name 1.0.0 $name; done
publish c 2.0.0 c
publish leaf 1.1.0 leaf
publish leaf 2.0.0 leaf

note 'A forced release beside a held one that was withdrawn'
publish a 2.0.0 a
publish c 1.1.0 c
index "$index" a-1.0.0 c-1.0.0
project forced 'a@^1 local=../local' c@^1
json fetch $(reviewed "$index")
cp "$pins/c-1.0.0" "$pins/kept"
echo 'yanked = true' >> "$pins/c-1.0.0"
index "$index" a-1.0.0 c-1.0.0 a-2.0.0 c-1.1.0
mv "$pins/kept" "$pins/c-1.0.0"
edit Kamotsu.toml '"^1"' '"^2"'
for words in plan check 'why c' fetch "fetch --index $index"; do
    # shellcheck disable=SC2086
    run $words
done
run update $(reviewed "$index") --preview
run update $(reviewed "$index") --preview --pin c=1.1.0
preview
apply
json fetch

note 'An empty selection, which grows again'
index "$index" leaf-1.0.0
project empty local=../local leaf@^1
run fetch $(reviewed "$index")
package ../local local local
preview
apply
show Kamotsu.sources.lock
json fetch
package ../local local local leaf@^1
run check
preview
apply
json fetch

note 'A forced release that needs another held pin'
publish a 1.0.1 a c@^1
publish a 2.0.0 a c@^2
index "$index" a-1.0.1 c-1.0.0
project transitive 'a@^1 local=../local' ''
json fetch $(reviewed "$index")
index "$index" c-2.0.0 a-2.0.0 a-1.0.1 c-1.0.0
edit Kamotsu.toml '"^1"' '"^2"'
run update $(reviewed "$index") --preview
json update $(reviewed "$index") --preview
run update $(reviewed "$index") --apply "sha256:$(printf '%064d' 0)"
show Kamotsu.sources.lock
run update c $(reviewed "$index") --preview
preview c
apply c
show Kamotsu.sources.lock
json fetch

note 'A dependency in another directory'
index "$index" leaf-1.0.0
project moved 'leaf@^1 local=../old' ''
mv ../local ../old
run fetch $(reviewed "$index")
mv ../old ../new
edit Kamotsu.toml '../old' '../new'
run plan
run update $(reviewed "$index") --preview
preview
apply
json fetch

note 'Another registry'
project other 'leaf@^1 local=../local' leaf@^1
run fetch $(reviewed "$index")
edit ../local/Kamotsu.toml '"example"' '"other"'
edit ../local/Kamotsu.toml '"^1"' '"~2"'
run update $(reviewed "$index") --preview
json update $(reviewed "$index") --preview
show Kamotsu.sources.lock

note 'From pinned to editable and back'
index "$index" leaf-1.0.0 x-1.0.0
project transitions 'leaf@^1 x@^1' ''
run fetch $(reviewed "$index")
package ../x x x
edit Kamotsu.toml 'x = { registry = "example", version = "^1" }' 'x = { path = "../x" }'
run update x $(reviewed "$index") --preview
run update $(reviewed "$index") --preview
preview
apply
show Kamotsu.sources.lock
edit Kamotsu.toml 'x = { path = "../x" }' 'x = { registry = "example", version = "^1" }'
run update $(reviewed "$index") --preview
preview
apply
json fetch

note 'A forced target that a pinned release names by its path'
publish parent 1.0.0 parent leaf=../leaf
index "$index" leaf-1.0.0 parent-1.0.0
project binding 'parent@* local=../local' leaf@^1
run fetch $(reviewed "$index")
run fetch $(reviewed "$index") --pin leaf=1.0.0
index "$index" leaf-1.0.0 parent-1.0.0 leaf-2.0.0
edit ../local/Kamotsu.toml '"^1"' '"^2"'
run update $(reviewed "$index") --preview
json update $(reviewed "$index") --preview
cp Kamotsu.toml before
echo 'leaf = { registry = "example", version = "^2" }' >> Kamotsu.toml
run update $(reviewed "$index") --preview
json update $(reviewed "$index") --preview
cp before Kamotsu.toml
run update $(reviewed "$index") --preview --pin leaf=1.0.0
preview --pin leaf=2.0.0
apply --pin leaf=2.0.0
json fetch

note 'An earlier index covers the pins that an update drops'
index "$index" leaf-1.0.0 gone-1.0.0
project continuity 'local=../local gone@^1' leaf@^1
run fetch $(reviewed "$index")
cp "$index" "$repos/earlier.toml"
index "$index" leaf-1.0.0 gone-1.0.0 leaf-1.1.0
edit Kamotsu.toml 'gone = ' '# gone = '
run update $(reviewed "$index") --preview
json update $(reviewed "$index") --preview --previous-index "$repos/earlier.toml"
echo rewritten > "$repos/gone/NOTES"
commit gone 1.0.0
index "$index" leaf-1.0.0 gone-1.0.0 leaf-1.1.0
run update $(reviewed "$index") --preview
run update $(reviewed "$index") --preview --previous-index "$repos/earlier.toml"

note 'A manifest that was edited after the preview'
index "$index" leaf-1.0.0
project stale local=../local leaf@^1
run fetch $(reviewed "$index")
index "$index" leaf-1.0.0 leaf-2.0.0 x-1.0.0
edit ../local/Kamotsu.toml '"^1"' '"^2"'
preview
cp ../local/Kamotsu.toml before
echo 'x = { registry = "example", version = "^1" }' >> ../local/Kamotsu.toml
apply
cp before ../local/Kamotsu.toml
edit ../local/Kamotsu.toml '"^2"' '"*"'
apply
tree .
cp before ../local/Kamotsu.toml
apply
tree .

note 'Several targets together, and no change'
index "$index" leaf-1.0.0 c-1.0.0
project together 'leaf@* c@* local=../local' ''
run fetch $(reviewed "$index")
index "$index" leaf-1.0.0 c-1.0.0 leaf-2.0.0 c-2.0.0
run update $(reviewed "$index") --preview
edit Kamotsu.toml 'edition = "2027"' 'edition = "2027"  # comment'
run update $(reviewed "$index") --preview
preview leaf c
preview c leaf
run update leaf leaf $(reviewed "$index") --preview
run update local $(reviewed "$index") --preview
run update leaf $(reviewed "$index") --preview
apply c leaf
preview c leaf
show Kamotsu.sources.lock
