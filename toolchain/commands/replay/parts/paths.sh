# The paths from a root to a package.
if [ "${replay:-}" != part ]; then echo "$0: check.sh runs this part" >&2; exit 2; fi
. "$shared/lib.sh"
. "$parts/objects.lib"

# needs PACKAGE...  The dependency lines for sibling directories.
needs() {
    if [ "$#" -gt 0 ]; then printf '[dependencies]\n'; fi
    for other in "$@"; do printf '%s = { path = "../%s" }\n' "$other" "$other"; done
}
# local NAME PACKAGE...  A library t/NAME with these dependencies.
local_library() {
    selected=$1
    shift
    library "$selected" "m_$selected" "$(needs "$@")
"
}
why() { run --package t/a why "$@"; }

# A diamond with a tail: a -> b, c; b, c -> d; d -> e.
local_library e
local_library d e
local_library c d
local_library b d
local_library a b c
for name in a b c d e; do why "$name"; done
for name in a d e; do
    why "$name" --all-paths
    run --message-format json --package t/a why "$name"
    run --message-format json --package t/a why "$name" --all-paths
done
why --all-paths e
why absent
why ''
why 'a"b\'
run --message-format json --package t/a why absent
cd t/a
run why e
cd "$work"
cd t/a/src
run --package .. why e
cd "$work"
ln -s t/a link
run --package link why d
rm link
run --package absent why a
run --message-format json --package absent why a
printf x > file
run --package file why a
run --message-format json --package file why a

# More paths than the short report shows: two, four, eight and more.
last=z0
local_library z0
for i in 1 2 3 4 5 6 7 8; do
    local_library "x$i" "$last"
    local_library "y$i" "$last"
    local_library "z$i" "x$i" "y$i"
    last=z$i
done
for i in 1 2 3; do
    run --package "t/z$i" why z0
    run --package "t/z$i" why z0 --all-paths
    run --message-format json --package "t/z$i" why z0
done
run --package t/z7 why z0 --all-paths
run --message-format json --package t/z7 why z0
run --package t/z8 why z0
run --package t/z8 why z0 --all-paths
run --package t/z8 why x1 --all-paths
run --message-format json --package t/z8 why z0 --all-paths

# Files that belong to the sources and files that do not.
mkdir -p t/e/proofs/m_e t/e/docs
printf 'proof\n' > t/e/proofs/m_e/one.proof
printf 'text\n' > t/e/docs/note
printf 'text\n' > t/e/src/note.txt
why e
printf 'lock\n' > t/e/Kamotsu.lock
why e
rm t/e/Kamotsu.lock
printf 'x' > t/e/src/Upper.mkt
why e
rm t/e/src/Upper.mkt
printf 'x' > t/e/src/bad-name.mkt
why e
run --message-format json --package t/a why e
rm t/e/src/bad-name.mkt
printf 'x' > t/e/src/m_e.MKT.mkt
why e
rm t/e/src/m_e.MKT.mkt
printf 'x' > t/e/proofs/stray.proof
why e
rm t/e/proofs/stray.proof
ln -s ../src/m_e.mkt t/e/src/other.mkt
why e
rm t/e/src/other.mkt
mkdir t/e/src/other.mkt
why e
rmdir t/e/src/other.mkt
printf 'x' > t/e/src/other.mkt
why e
rm t/e/src/other.mkt
chmod 000 t/e/src/m_e.mkt
why e
chmod 600 t/e/src/m_e.mkt
mv t/e/src t/e/moved
why e
ln -s moved t/e/src
why e
rm t/e/src
printf x > t/e/src
why e
rm t/e/src
mv t/e/moved t/e/src
mv t/e/Kamotsu.toml t/e/saved
why e
ln -s saved t/e/Kamotsu.toml
why e
rm t/e/Kamotsu.toml
mkdir t/e/Kamotsu.toml
why e
rmdir t/e/Kamotsu.toml
mv t/e/saved t/e/Kamotsu.toml
mv t/e/src/m_e.mkt t/e/src/m_f.mkt
why e
mv t/e/src/m_f.mkt t/e/src/m_e.mkt

# Manifests of the root and of a dependency.
for text in 'a = ' '[package]' 'a = "\q"' "$(printf '\377')" "$(printf '# \303\251\n[package]\nname = 1')"; do
    cp t/e/Kamotsu.toml saved
    printf '%s' "$text" > t/e/Kamotsu.toml
    why e
    run --package t/e why e
    run --message-format json --package t/a why e
    cp saved t/e/Kamotsu.toml
done
sed 's/makoto = "0.1.0"/makoto = "0.0.9"/' t/e/Kamotsu.toml > changed
cp changed t/e/Kamotsu.toml
why e
local_library e

# Edges.
library d m_d '[dependencies]
f = { path = "../e" }
'
why e
library d m_d '[dependencies]
e = { path = "../absent" }
'
why e
library d m_d '[dependencies]
e = { path = "../e/Kamotsu.toml" }
'
why e
library d m_d '[dependencies]
e = { version = "0.1.0", registry = "m" }
'
why e
run --message-format json --package t/a why e
library d m_d '[dependencies]
a = { path = "../a" }
'
why e
library d m_d '[dependencies]
e = { path = "../e" }
'
rm -rf t/f
cp -R t/e t/f
library c m_c '[dependencies]
e = { path = "../f" }
'
why e
library c m_c '[dependencies]
f = { path = "../e" }
'
why e
rm -rf t/f
library c m_d '[dependencies]
d = { path = "../d" }
'
why e
local_library c d
sed '/^\[library\]/,/^modules/d' t/e/Kamotsu.toml > changed
cp changed t/e/Kamotsu.toml
why e
run --package t/e why e
mv t/e/src/m_e.mkt t/e/src/lib.mkt
run --package t/e why e
mv t/e/src/lib.mkt t/e/src/main.mkt
run --package t/e why e
local_library e
sed 's/makoto = "0.1.0"/makoto = "0.2.0"/' t/e/Kamotsu.toml > changed
cp changed t/e/Kamotsu.toml
why e
local_library e

# A generator belongs to the snapshot.
library e m_e "[generator]
tool = \"tools/g.wasm\"
tool_sha256 = \"$S\"
inputs = [\"data/one\"]
inputs_sha256 = \"$S\"
outputs = [\"src/m_e.mkt\"]
"
why e
mkdir t/e/tools t/e/data
printf x > t/e/tools/g.wasm
why e
printf 'one\n' > t/e/data/one
why e
rm t/e/data/one
ln -s ../tools/g.wasm t/e/data/one
why e
local_library e

# Pinned packages.
for name in a b c d; do local_library "$name"; done
local_library b d
local_library c d
local_library a b c
edges='[edges.a]
b = "../b"
c = "../c"

[edges.b]
d = "../d"

[edges.c]
d = "../d"

[edges.d]'
pack "$edges" '' a b c d
for name in a b d; do
    run --package b why "$name"
    run --message-format json --package b why "$name"
done
run --package b why d --all-paths
run --package b why absent
printf x > b/Kamotsu.toml
run --package b why d
rm b/Kamotsu.toml
printf x > b/Kamotsu.sources.lock
run --package b why d
run --message-format json --package b why d
rm -rf t b link
