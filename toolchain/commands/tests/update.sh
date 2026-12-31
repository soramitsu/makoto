# `update` of a pinned root from a catalog and from an index.
# shellcheck disable=SC2046
. "$tests/lib.sh"
profile=makoto-linear/3
publish leaf 1.0.0 leaf
publish stable 1.0.0 stable
publish extra 1.0.0 extra
publish root 1.0.0 root leaf=../leaf stable=../stable
catalog repos/sources.toml root-1.0.0 leaf-1.0.0 stable-1.0.0 extra-1.0.0
mkdir control
cd control
json fetch --catalog ../repos/sources.toml --root root
run update leaf --catalog ../repos/sources.toml --preview
json update leaf --catalog ../repos/sources.toml --preview
note 'Another commit of each'
cat > ../repos/leaf/Kamotsu.toml <<'END'
[package]
name = "leaf"
version = "1.0.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["leaf"]

[dependencies]
extra = { path = "../extra" }

[capabilities]
io = true
END
file ../repos/leaf/Kotowari.toml '[specification]
positive_examples = 2'
commit leaf 1.0.0
echo edited > ../repos/stable/README
commit stable 1.0.0
cp ../repos/sources.toml ../repos/old.toml
catalog ../repos/sources.toml root-1.0.0 leaf-1.0.0 stable-1.0.0 extra-1.0.0
run update leaf --catalog ../repos/sources.toml --preview
json update leaf --catalog ../repos/sources.toml --preview
leaf=$(member proposal_digest)
json fetch --catalog ../repos/sources.toml
run update absent --catalog ../repos/sources.toml --preview
run update extra --catalog ../repos/sources.toml --preview
run update leaf --catalog ../repos/old.toml --apply "$leaf"
run update leaf --catalog ../repos/sources.toml --apply "sha256:$(printf '%064d' 0)"
json update stable --catalog ../repos/sources.toml --preview
stable=$(member proposal_digest)
run update stable --catalog ../repos/sources.toml --apply "$stable"
show Kamotsu.sources.lock
run update leaf --catalog ../repos/sources.toml --apply "$leaf"
json update leaf --catalog ../repos/sources.toml --preview
leaf=$(member proposal_digest)
json update leaf --catalog ../repos/sources.toml --apply "$leaf"
show Kamotsu.sources.lock
run plan
run update leaf --index ../repos/sources.toml --preview
cd ..
note 'By versions'
rm -f repos/leaf/Kotowari.toml
publish leaf 1.1.0 leaf
publish leaf 1.2.0 leaf extra@^1
publish leaf 2.0.0 leaf
publish left 1.0.0 left 'leaf@~1.1'
publish left 1.3.0 left 'leaf@^1'
publish app 1.0.0 app 'left@^1' 'leaf@^1'
index repos/first.toml app-1.0.0 left-1.0.0 leaf-1.1.0
index repos/second.toml app-1.0.0 left-1.0.0 left-1.3.0 leaf-1.1.0 leaf-1.2.0 leaf-2.0.0 extra-1.0.0
mkdir versions
cd versions
first=../repos/first.toml
second=../repos/second.toml
run update leaf --index $second --preview
json fetch $(reviewed $first) --root app --version ^1
run update leaf $(reviewed $second) --preview
json update leaf $(reviewed $second) --preview
json update left $(reviewed $second) --preview
run update left leaf $(reviewed $second) --preview
json update leaf left $(reviewed $second) --preview
both=$(member proposal_digest)
run update left leaf --index $second --expect-index "sha256:$(printf '%064d' 0)" --preview
run update left leaf $(reviewed $second) --previous-index $first --preview
run update left leaf $(reviewed $first) --previous-index $second --preview
run update left $(reviewed $second) --pin leaf=1.1.0 --preview
run update left $(reviewed $second) --pin leaf=2.0.0 --preview
run update app $(reviewed $second) --preview
run update left --catalog ../repos/sources.toml --preview
run update left leaf $(reviewed $second) --apply "$both"
show Kamotsu.sources.lock
run update left leaf $(reviewed $second) --apply "$both"
json update left leaf $(reviewed $second) --preview
tree .
