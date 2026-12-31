# A root that is edited in place and pins its registry dependencies.
# shellcheck disable=SC2046
. "$tests/lib.sh"
bare=yes
profile=makoto-linear/3
publish leaf 1.0.0 leaf
publish leaf 1.1.0 leaf
publish leaf 1.2.0 local
publish side 1.0.0 side leaf@^1
package first/app app app local=../local
package first/local local local leaf@^1
index repos/index.toml leaf-1.0.0
index repos/more.toml leaf-1.0.0 leaf-1.1.0 leaf-1.2.0 side-1.0.0
cd first/app
first=../../repos/index.toml
more=../../repos/more.toml
run fetch --index $first
run plan
json plan
run fetch
run fetch $(reviewed $first) --root app
run fetch $(reviewed $first) --version ^1
json fetch $(reviewed $first)
show Kamotsu.sources.lock
run fetch
run check
run plan
json plan
run why leaf
json why leaf
tree ..
note 'Newer versions, one of which owns a module of the root'
json fetch $(reviewed $more)
rm -f Kamotsu.sources.lock
json fetch $(reviewed $more)
show Kamotsu.sources.lock
run fetch $(reviewed $more) --pin leaf=1.0.0
note 'The declaration moves away from the lock'
edit ../local/Kamotsu.toml '"^1"' '"~1.0"'
for words in plan 'why leaf' generate fetch "fetch $(reviewed $more)" "fetch --index $more" 'generate --inputs-digest' \
    check build test run prove audit "audit --index $more" lint 'explain anything' proof-coverage; do
    # shellcheck disable=SC2086
    run $words
done
json plan
run update $(reviewed $more) --preview
json update $(reviewed $more) --preview
proposal=$(member proposal_digest)
run update local $(reviewed $more) --preview
run update leaf --catalog $more --preview
run update $(reviewed $more) --apply "sha256:$(printf '%064d' 0)"
json update $(reviewed $more) --apply "$proposal"
show Kamotsu.sources.lock
run plan
run update $(reviewed $more) --preview
note 'A new request and a removed one'
edit ../local/Kamotsu.toml '"~1.0"' '"^1"'
edit Kamotsu.toml '[dependencies]' '[dependencies]
side = { registry = "example", version = "^1" }'
json update $(reviewed $more) --preview
proposal=$(member proposal_digest)
run update $(reviewed $more) --apply "$proposal"
show Kamotsu.sources.lock
edit Kamotsu.toml 'side = ' '# side = '
edit ../local/Kamotsu.toml 'leaf = ' '# leaf = '
json update $(reviewed $more) --preview
proposal=$(member proposal_digest)
json update $(reviewed $more) --apply "$proposal"
show Kamotsu.sources.lock
run plan
note 'Locks that were edited'
edit ../local/Kamotsu.toml '# leaf = ' 'leaf = '
rm -f Kamotsu.sources.lock
run fetch $(reviewed $first)
cp Kamotsu.sources.lock ../good.lock
forge() { # FROM TO
    cp ../good.lock Kamotsu.sources.lock
    edit Kamotsu.sources.lock "$1" "$2"
    run plan
}
forge '["app", "local"]' '[]'
forge '["app", "local"]' '["local"]'
forge '["app", "local"]' '["local", "app"]'
forge '["app", "local"]' '["app", "local", "local"]'
forge '["app", "local"]' '["app", "leaf", "local"]'
forge 'leaf = "1.0.0"' 'leaf = "2.0.0"'
forge 'leaf = "1.0.0"' 'leaf = "1.0.1"'
forge 'leaf = "1.0.0"' 'unknown = "1.0.0"'
forge 'registry = "example"' 'registry = "other"'
forge 'local = "../local"' 'leaf = "../leaf"'
forge '[edges.leaf]' ''
forge 'format = 3' 'format = 2'
forge 'format = 3' 'format = 4'
forge 'format = 3' 'format = 3 # comment'
forge 'root = "app"' 'root = "local"'
forge '[edges.leaf]' '[edges.leaf]
leaf = "../leaf"'
forge '[edges.leaf]' '[edges.leaf]
local = "../local"'
note 'A package that nothing reaches, among the pins and among the editable names'
cp ../good.lock Kamotsu.sources.lock
edit Kamotsu.sources.lock '[edges.app]' "[packages.zzz]
$(cat ../../pins/leaf-1.0.0)

[edges.app]"
edit Kamotsu.sources.lock '[registry]' '[edges.zzz]

[registry]'
edit Kamotsu.sources.lock 'leaf = "1.0.0"' 'leaf = "1.0.0"
zzz = "1.0.0"'
run plan
cp ../good.lock Kamotsu.sources.lock
edit Kamotsu.sources.lock '"local"]' '"local", "zzz"]'
edit Kamotsu.sources.lock '[registry]' '[edges.zzz]

[registry]'
run plan
cp ../good.lock Kamotsu.sources.lock
note 'The store'
mv objects ../objects
mkdir ../outside
ln -s ../outside objects
run plan
run fetch $(reviewed $first)
rm -f objects
run fetch $(reviewed $first)
run bundle export ../bundle
run update leaf $(reviewed $more) --preview --replace leaf=../local
edit Kamotsu.toml 'name = "app"' 'name = "different"'
run plan
rm Kamotsu.toml
run plan
tree ..
