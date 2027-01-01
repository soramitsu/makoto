# `new` and `fmt`.
. "$tests/lib.sh"
run new demo
tree .
show demo/Kamotsu.toml
show demo/src/main.mkt
run --package demo fmt --check
run new demo
json new demo
json new other-name
for name in 9a a.b 'a b' '' main a/b ../x -a A_b-c Kamotsu; do run new "$name"; done
run --package absent new x
file taken text
run new taken
tree .
note 'The formatter'
cd demo
file src/main.mkt 'fn main()   uses io {
  let x=1u8;
      print( "hello" ) ;
}'
run fmt --check
json fmt --check
show src/main.mkt
run fmt
show src/main.mkt
run fmt
json fmt
run fmt --check
json fmt --check
file src/broken.mkt 'fn main( {'
file src/broken.spec.mkt 'pub fn x()   ensures true;'
run fmt
json fmt --check
rm src/broken.mkt
run fmt --check
run fmt
show src/broken.spec.mkt
rm src/broken.spec.mkt
printf 'fn a() { }\r\n// \377\n' > src/bytes.mkt
run fmt --check
rm src/bytes.mkt
ln -s main.mkt src/linked.mkt
run fmt --check
rm src/linked.mkt
mkdir src/dir.mkt
run fmt --check
rmdir src/dir.mkt
file notes.mkt 'fn  x( ) { }'
run fmt --check
