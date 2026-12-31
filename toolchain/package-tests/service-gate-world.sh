# The inputs of the outer world from a file: each test starts with the same
# ones, in the interpreter and in checked native code (kotowari/09 section 4).
. "$here/lib.sh"
mkdir -p world/src
cp "$fixtures/services_gate/world.mkt" world/src/main.mkt
sed '/^\[capabilities\]$/q' "$fixtures/services_gate/gate/Kamotsu.toml" > world/Kamotsu.toml
for name in rand time env io alloc thread; do echo "$name = true"; done >> world/Kamotsu.toml
policy world/Kotowari.toml rand time env io alloc thread
cd world
inputs() { # MODE RANDOM
    printf '{"args":["x\\u0000#","oversize"],"env":{"A":"#","MODE":"%s"},"random_hex":"%s","steady_ms":[1234,1],"unix_ms":[6543,8765]}' "$1" "$2" > world.json
}
inputs 'aébc' 0001ff0203
json test --native --world world.json
brief
note 'A value that no environment can have'
inputs 'a\u0000ébc' 0001ff0203
json test --native --world world.json
brief
note 'Too few random bytes'
inputs 'a\u0000ébc' 0001ff02
json test --native --world world.json
brief
