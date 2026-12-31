# Commands that compile what they check. The package tool refuses them so far,
# and check.sh runs this part only by name.
. "$tests/lib.sh"
profile=makoto-linear/3
publish leaf 1.0.0 leaf
publish root 1.0.0 root leaf=../leaf
catalog repos/sources.toml root-1.0.0 leaf-1.0.0
mkdir control empty
cd control
json fetch --catalog ../repos/sources.toml --root root
lock=$(member source_lock)
run bundle export ../out
cd ../empty
run bundle verify ../out
json bundle verify ../out
run bundle verify ../out --expect-source-lock "$lock"
note 'An extra directory in a package and a file beside the lock'
mkdir "../out/objects/$(sed -n 's/^sha256 = "\(.*\)"/\1/p' "$pins/leaf-1.0.0")/none"
file ../out/notes text
run bundle verify ../out
note 'Sources that do not compile'
file "$repos/leaf/src/leaf.mkt" 'pub fn value() -> u8 { word }'
commit leaf 1.0.0
catalog "$repos/sources.toml" root-1.0.0 leaf-1.0.0
mkdir ../other
cd ../other
run fetch --catalog ../repos/sources.toml --root root
run bundle export ../wrong
run bundle verify ../wrong
json bundle verify ../wrong
