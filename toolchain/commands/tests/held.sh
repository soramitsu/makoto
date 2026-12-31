# Updates that hold the other pins, notices of an index, and a lock that is
# read again. The packages are those of the tests in
# crates/kamotsu/src/sources/{registry,commands/workflow}_tests.
# shellcheck disable=SC2046
. "$tests/lib.sh"
profile=makoto-linear/3
begin() { # DIRECTORY TITLE
    cd "$work"
    mkdir "$1"
    repos=$work/$1/repos pins=$work/$1/pins
    cd "$1"
    note "$2"
    mkdir control
}
index=../repos/index.toml
first() { # NAME-VERSION ... : the lock that the updates start from
    index "$repos/first.toml" "$@"
    cd control
    run fetch $(reviewed ../repos/first.toml) --root app --version '^1' ${pinned:-}
}
update() { run update "$@" $(reviewed "$index") --preview; }
preview() { json update "$@" $(reviewed "$index") --preview; }

begin mutual 'Releases that need each other'
publish app 1.0.0 app 'a@*' 'b@*' 'c@*'
publish a 1.0.0 a b@^1
publish a 1.5.0 a b@^1
publish a 2.0.0 a b@^2
for number in 1.0.0 1.5.0 2.0.0; do publish b $number b; done
for number in 1.0.0 1.1.0; do publish c $number c; done
first app-1.0.0 a-1.0.0 b-1.0.0 c-1.0.0
index "$repos/index.toml" app-1.0.0 a-1.0.0 a-2.0.0 b-1.0.0 b-2.0.0 c-1.0.0 c-1.1.0
update a
preview a
update b
update a b
preview a b
preview b a
note 'A release between them'
index "$repos/index.toml" app-1.0.0 a-1.0.0 a-1.5.0 a-2.0.0 b-1.0.0 b-1.5.0 b-2.0.0 c-1.0.0 c-1.1.0
update a
preview a
preview b
show Kamotsu.sources.lock

begin range 'A range of the root'
publish app 1.0.0 app a@^1
publish a 1.0.0 a
publish a 2.0.0 a
first app-1.0.0 a-1.0.0
index "$repos/index.toml" app-1.0.0 a-1.0.0 a-2.0.0
update a
preview a

begin dropped 'A target that the new selection does not reach'
publish app 1.0.0 app 'a@*'
publish x 1.0.0 x
publish a 1.0.0 a 'x@*'
publish a 2.0.0 a
first app-1.0.0 a-1.0.0 x-1.0.0
index "$repos/index.toml" app-1.0.0 a-1.0.0 a-2.0.0 x-1.0.0
update a x
preview a

begin path 'A target that a held release names by its path'
publish app 1.0.0 app 'a@*' 'b@*'
publish a 1.0.0 a leaf=../leaf
publish b 1.0.0 b leaf@^1
publish b 2.0.0 b leaf@^2
publish leaf 1.0.0 leaf
publish leaf 2.0.0 leaf
pinned='--pin leaf=1.0.0'
first app-1.0.0 a-1.0.0 b-1.0.0 leaf-1.0.0
pinned=
index "$repos/index.toml" app-1.0.0 a-1.0.0 b-1.0.0 b-2.0.0 leaf-1.0.0 leaf-2.0.0
update leaf b
update leaf b --pin leaf=2.0.0
preview leaf b --pin leaf=2.0.0

begin support 'A target whose next release needs a held one to move'
publish app 1.0.0 app 'target@*'
publish target 1.0.0 target support@^1
publish support 1.0.0 support
publish target 2.0.0 target support@^2
publish support 2.0.0 support
first app-1.0.0 target-1.0.0 support-1.0.0
index "$repos/index.toml" app-1.0.0 target-1.0.0 target-2.0.0 support-1.0.0 support-2.0.0
update target
publish target 1.1.0 target support@^1
index "$repos/index.toml" app-1.0.0 target-1.0.0 target-2.0.0 target-1.1.0 support-1.0.0 support-2.0.0
update target

begin toolchain 'A release whose dependency needs another toolchain'
publish app 1.0.0 app 'a@*'
publish a 1.0.0 a x@^1
publish a 2.0.0 a x@^2
publish x 1.0.0 x
language=0.3.0
publish x 2.0.0 x
language=
first app-1.0.0 a-1.0.0 x-1.0.0
index "$repos/index.toml" app-1.0.0 a-1.0.0 a-2.0.0 x-1.0.0 x-2.0.0
update a x
preview a x
mkdir ../fresh
cd ../fresh
json fetch $(reviewed $index) --root app --version '^1'

begin mixed 'One release that needs another toolchain and one that is held back'
publish app 1.0.0 app 'a@*' 'y@*'
publish a 1.0.0 a x@^1
publish a 1.5.0 a x@^1
publish a 2.0.0 a x@^2
publish x 1.0.0 x y@^1
publish x 2.0.0 x y@^2
language=0.3.0
publish x 2.1.0 x y@^1
language=
publish y 1.0.0 y
publish y 2.0.0 y
first app-1.0.0 a-1.0.0 x-1.0.0 y-1.0.0
index "$repos/index.toml" app-1.0.0 a-1.0.0 a-1.5.0 a-2.0.0 x-1.0.0 x-2.0.0 x-2.1.0 y-1.0.0 y-2.0.0
update a x
preview a x

begin yanked 'A withdrawn release that is locked, and one that is gone'
publish app 1.0.0 app 'legacy@*' 'upgrade@*'
publish legacy 1.1.0 legacy
publish upgrade 1.0.0 upgrade
publish upgrade 2.0.0 upgrade
first app-1.0.0 legacy-1.1.0 upgrade-1.0.0
cp "$pins/legacy-1.1.0" "$pins/legacy-9.0.0"
echo 'yanked = true' >> "$pins/legacy-1.1.0"
index "$repos/index.toml" app-1.0.0 legacy-9.0.0 legacy-1.1.0 upgrade-1.0.0 upgrade-2.0.0
update upgrade
preview upgrade
index "$repos/index.toml" app-1.0.0 upgrade-1.0.0 upgrade-2.0.0
update upgrade
index "$repos/index.toml" app-1.0.0 legacy-1.1.0 upgrade-1.0.0 upgrade-2.0.0
mkdir ../fresh
cd ../fresh
run fetch $(reviewed $index) --root app --version '^1'

for parent in zparent aparent; do
    begin $parent "A withdrawn release that the path of $parent holds"
    publish app 1.0.0 app left@^1
    publish left 1.0.0 left helper@^1 $parent@^1
    publish $parent 1.0.0 $parent helper=../helper
    publish helper 1.0.0 helper
    publish helper 1.1.0 helper
    pinned='--pin helper=1.0.0'
    first app-1.0.0 left-1.0.0 $parent-1.0.0 helper-1.0.0
    pinned=
    echo 'yanked = true' >> "$pins/helper-1.0.0"
    index "$repos/index.toml" app-1.0.0 left-1.0.0 $parent-1.0.0 helper-1.0.0 helper-1.1.0
    update left
    preview $parent
done

begin history 'An index that changes a release which is not selected'
publish leaf 1.0.0 leaf
publish leaf 1.1.0 leaf
index "$repos/first.toml" leaf-1.0.0 leaf-1.1.0
package control app app leaf@^1
cd control
run fetch $(reviewed ../repos/first.toml) --pin leaf=1.0.0
echo rewritten >> "$repos/leaf/README"
commit leaf 1.1.0
index "$repos/index.toml" leaf-1.0.0 leaf-1.1.0
run fetch $(reviewed $index) --previous-index ../repos/first.toml
run fetch $(reviewed $index)
run fetch $(reviewed $index) --pin leaf=1.1.0
run fetch --index $index
json fetch --index $index
edit "$repos/index.toml" 'registry = "example"' 'registry = "other"'
run fetch --index $index
run fetch $(reviewed $index)
show Kamotsu.sources.lock

begin advisory 'A notice for a held release of an editable root'
publish leaf 1.0.0 leaf
index "$repos/first.toml" leaf-1.0.0
package control app app leaf@^1
cd control
run fetch $(reviewed ../repos/first.toml)
package . app app leaf@~1.0 local=local
package local local local
cp "$pins/leaf-1.0.0" "$pins/plain"
printf 'yanked = true\nadvisory = "Known issue"\n' >> "$pins/leaf-1.0.0"
index "$repos/index.toml" leaf-1.0.0
run update $(reviewed $index) --previous-index ../repos/first.toml --preview
json update $(reviewed $index) --previous-index ../repos/first.toml --preview
proposal=$(member proposal_digest)
{ cat "$pins/plain"; printf 'yanked = true\nadvisory = "Known issue with new mitigation"\n'; } > "$pins/leaf-1.0.0"
index "$repos/index.toml" leaf-1.0.0
run update $(reviewed $index) --previous-index ../repos/first.toml --apply "$proposal"
json update $(reviewed $index) --previous-index ../repos/first.toml --preview
proposal=$(member proposal_digest)
json update $(reviewed $index) --previous-index ../repos/first.toml --apply "$proposal"
show Kamotsu.sources.lock
run fetch

begin notice 'A notice for a dependency of a pinned root'
publish app 1.0.0 app leaf=../leaf
publish leaf 1.0.0 leaf
pinned='--pin leaf=1.0.0'
first app-1.0.0 leaf-1.0.0
pinned=
echo 'advisory = "upgrade recommended"' >> "$pins/leaf-1.0.0"
index "$repos/index.toml" app-1.0.0 leaf-1.0.0
run registry diff ../repos/first.toml $index
json registry diff ../repos/first.toml $index
run update leaf $(reviewed $index) --previous-index ../repos/first.toml --pin leaf=1.0.0 --preview
json update leaf $(reviewed $index) --previous-index ../repos/first.toml --pin leaf=1.0.0 --preview
proposal=$(member proposal_digest)
run update leaf $(reviewed $index) --previous-index ../repos/first.toml --pin leaf=1.0.0 --apply "sha256:$(printf '%064d' 0)"
json update leaf $(reviewed $index) --previous-index ../repos/first.toml --pin leaf=1.0.0 --apply "$proposal"
show Kamotsu.sources.lock
note 'The same lock with another root, other pins and other records'
run fetch --root other
run fetch --version '*'
run fetch $(reviewed $index) --root app --version '^1' --pin app=2.0.0
run fetch $(reviewed $index) --root app --version '^1' --pin extra=1.0.0
publish leaf 2.0.0 leaf
echo rewritten >> "$repos/app/README"
commit app 1.0.0
edit "$pins/leaf-2.0.0" github.com/example/ github.com/another/
index "$repos/index.toml" app-1.0.0 leaf-2.0.0
run fetch $(reviewed $index)
json fetch $(reviewed $index)

begin race 'A lock that another command writes during the acquisition'
publish app 1.0.0 app
publish app 1.1.0 app
index "$repos/first.toml" app-1.0.0
index "$repos/index.toml" app-1.0.0 app-1.1.0
mkdir other tools
cd other
run fetch $(reviewed $index) --root app --version '=1.1.0'
cd ..
first app-1.0.0
preview app
proposal=$(member proposal_digest)
git=$(command -v git)
cat > ../tools/git << END
#!/bin/sh
cp "$work/race/other/Kamotsu.sources.lock" "$work/race/control/Kamotsu.sources.lock"
exec "$git" "\$@"
END
chmod +x ../tools/git
mv "objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/app-1.1.0")" ../moved
usual=$PATH
export PATH="$work/race/tools:$usual"
run update app $(reviewed "$index") --apply "$proposal"
export PATH="$usual"
show Kamotsu.sources.lock
tree .
