# Source bundles that are refused: the lock, the objects, the manifests in
# them and the graph that they describe.
if [ "${replay:-}" != part ]; then echo "$0: check.sh runs this part" >&2; exit 2; fi
. "$shared/lib.sh"
. "$parts/objects.lib"

# lock TEXT  A bundle b that has only a lock.
lock() {
    rm -rf b
    mkdir b
    printf '%s\n' "$1" > b/Kamotsu.sources.lock
}

# manifest TEXT  A bundle whose only package a has this manifest.
manifest() {
    library a one
    printf '%s\n' "$1" > t/a/Kamotsu.toml
    pack '[edges.a]' '' a
    run bundle verify b
}

run bundle
run bundle verify
run bundle verify absent
run bundle verify ''
run bundle export
printf x > file
mkdir empty
ln -s empty link
run bundle verify file
run bundle verify link
run bundle verify empty
run --message-format json bundle verify empty
run bundle verify empty/
run --package empty bundle verify .
run bundle verify empty --expect-source-lock sha256:12
mkdir -p b/Kamotsu.sources.lock
run bundle verify b
rm -rf b
mkdir b
ln -s ../file b/Kamotsu.sources.lock
run bundle verify b
rm b/Kamotsu.sources.lock
printf x > b/Kamotsu.sources.lock
chmod 000 b/Kamotsu.sources.lock
run bundle verify b
chmod 600 b/Kamotsu.sources.lock
printf 'a\377' > b/Kamotsu.sources.lock
run bundle verify b

# The text of the lock.
for text in '' 'format = 1' 'format = "1"' 'format = -1' 'format = 1
root = 1' 'format = 1
root = "a"' 'format = 1
root = "a"
editable = 1' 'format = 1
root = "a"
editable = [1]' 'format = 1
root = "a"
packages = 1' 'format = 1
root = "a"
packages = []' 'format = 1
root = "a"
packages.a = 1' 'format = 1
root = "a"
packages.a = {}' 'format = 1
root = "a"
packages.a = {x=1}' 'format = 1
root = "a"
packages.a = {url="x"}' 'format = 1
root = "a"
packages.a = {url="x",revision="y"}' 'format = 1
root = "a"
packages.a = []' 'format = 1
root = "a"
packages.a = ["x",1]' 'format = 1
root = "a"
packages.a = ["x","y"]' 'format = 1
root = "a"
[packages]' 'format = 1
root = "a"
[packages]
[edges]
a = 1' 'format = 1
root = "a"
[packages]
[edges.a]
b = 1' 'format = 1
root = "a"
[packages]
[edges.a]
b = { registry = "x" }' 'format = 1
root = "a"
[packages]
[edges.a]
b = { registry = "x", version = 1 }' 'format = 1
root = "a"
[packages]
[edges.a]
b = ["x"]' 'format = 1
root = "a"
[packages]
[edges.a.b]
registry = "x"
version = "1"
other = 2' 'format = 1
root = "a"
[packages]
[edges]
[registry]' 'format = 1
root = "a"
[packages]
[edges]
[registry]
name = "x"' 'format = 1
root = "a"
[packages]
[edges]
[registry]
name = "x"
index_digest = "y"' 'format = 1
root = "a"
[packages]
[edges]
[registry]
name = "x"
index_digest = 1' "format = 1
root = \"a\"
[packages]
[edges]
[registry]
name = \"x\"
index_digest = \"$D\"" "format = 1
root = \"a\"
[packages]
[edges]
[registry]
name = \"x\"
index_digest = \"$D\"
root_requirement = 1" "format = 1
root = \"a\"
[packages]
[edges]
[registry]
name = \"x\"
index_digest = \"$D\"
versions = 1" 'format = 1
root = "a"
[packages]
[edges]
[registry.versions]
a = 1' 'format = 1
root = "a"
[packages]
[edges]
[registry]
other = 1' 'format = 1
root = "a"
packages = {}
edges = {}
registry = 1' 'format = 1
root = "a"
packages = {}
edges = {}
registry = ["x"]' "format = 1
root = \"a\"
packages = {}
edges = {}
registry = [\"x\", \"$D\"]" "format = 1
root = \"a\"
packages = {}
edges = {}
registry = [\"x\", \"$D\", \"\"]" 'format = 1
root = "a"
other = 1' 'format = 1
root = "a"
root = "b"' 'format = 1
root = "a"
[packages]
[edges]' 'format = 0
root = "a"
[packages]
[edges]' 'format = 1
root = "a"
editable = ["a"]
[packages]
[edges]' 'format = 2
root = "a"
[packages]
[edges]' 'format = 3
root = "a"
[packages]
[edges]'; do
    lock "$text"
    run bundle verify b
done
lock 'format = 1'
run --message-format json bundle verify b

# Valid values that do not fit together.
one="format = 1
root = \"a\"
$(pin a "$S")"
two="$one
$(pin b "$S")"
for text in "$one" "$one

[edges.b]" "$one

[edges.a]
b = \"../b\"" "$one

[edges.a]
a = [\"x\", \"y\"]" "$one

[edges]
a = {}" "$one

[edges.a]
a = '../a'" "$two

[edges.a]" "$two

[edges.b]

[edges.a]" "format = 1
root = \"c\"
$(pin a "$S")

[edges.a]" "$one
$(pin b "$S" | sed 's/packages.b/packages."b c"/')

[edges.a]

[edges.\"b c\"]"; do
    lock "$text"
    run bundle verify b
done
for change in 's|https://github.com|http://github.com|' 's|/o/a|/o/.a|' 's|/o/a|/o|' 's|/o/a|/o_/a|' 's|/o/a|/o/a/b|' \
    's|/o/a|/o/_a.b|' 's/1111$/111/' 's/"1/"A/' 's/2"$/F"/' 's/2"$/"/'; do
    lock "$one

[edges.a]"
    sed "$change" b/Kamotsu.sources.lock > b/x
    mv b/x b/Kamotsu.sources.lock
    run bundle verify b
done

# Registry selections. chosen REQUIREMENT VERSION-A VERSION-B EDGE
chosen() {
    lock "format = 2
root = \"a\"
$(pin a "$S")
$(pin b "$S")

[edges.a.b]
registry = \"${5:-m}\"
version = \"$4\"

[edges.b]

[registry]
name = \"m\"
index_digest = \"$D\"
root_requirement = \"$1\"

[registry.versions]
a = \"$2\"
b = \"$3\""
    note "$(sed -n '/^root_requirement/p' b/Kamotsu.sources.lock)"
    run bundle verify b
}
chosen '^1' 1.0.0 1.0.0 '^1'
chosen '^1' 0.1.0 1.0.0 '^1'
chosen '^1' 1.0.0 0.1.0 '^1'
chosen '^1' 1.0 1.0.0 '^1'
chosen '' 1.0.0 1.0.0 '^1'
chosen '01' 1.0.0 1.0.0 '^1'
chosen '1' 1.0.0 1.0.0 '1.q'
chosen '1' 1.0.0 1.0.0 '1' other
for range in '*' ' 1 ' '1.*' '1.*.1' '1.*.*' '* 1' '*,1' '1,*' '1,' ',1' '1 1' '>=1, <2' '>1' '>1.0' '>1.0.0' '<1' '<1.0.1' '<=1' '<=0.9' \
    '=1' '=1.0.1' '~1' '~1.1' '~1.0.0' '1.0.0-a' '>1.0.0-a' '=1.0.0-a' '1.0.0+b' '1.0.0-01' '1.0.0-' '1.0.0-a..b' '1.0.0+' '1.0.0-a_b' \
    '^' '>' '==1' '1.' '1.2.3.4' 'a' '1a' 'é' '1é' "1'" '18446744073709551615' '18446744073709551616' '00' '>=' '1.x' 'X' '1.X.0' '1.0.0 - 2'; do
    note "range $range"
    chosen '1' 1.0.0 1.0.0 "$range"
done
lock "format = 2
root = \"a\"
$(pin a "$S")

[edges.a]

[registry]
name = \"m\"
index_digest = \"$D\"
root_requirement = \"1\"

[registry.versions]
b = \"1.0.0\""
run bundle verify b
sed 's/name = "m"/name = "m m"/; s/^b = /a = /' b/Kamotsu.sources.lock > b/x
mv b/x b/Kamotsu.sources.lock
run bundle verify b

# Objects.
library a one
pack '[edges.a]' '' a
run bundle verify b --expect-source-lock "$D"
printf x > b/Kamotsu.toml
run bundle verify b
rm b/Kamotsu.toml
printf x > b/objects/extra
run bundle verify b
rm b/objects/extra
mv b/objects b/moved
run bundle verify b
printf x > b/objects
run bundle verify b
rm b/objects
mkdir b/objects
run bundle verify b
sum=$(sealed t/a)
printf x > "b/objects/$sum"
run bundle verify b
rm "b/objects/$sum"
cp -R b/moved/. b/objects
printf x > "b/objects/$sum/new"
run bundle verify b
rm "b/objects/$sum/new"
chmod 755 "b/objects/$sum/Kamotsu.toml"
run bundle verify b
chmod 644 "b/objects/$sum/Kamotsu.toml"
ln -s Kamotsu.toml "b/objects/$sum/link"
run bundle verify b
rm "b/objects/$sum/link"
ln -s src "b/objects/$sum/link"
run bundle verify b
rm "b/objects/$sum/link"
mkfifo "b/objects/$sum/pipe"
run bundle verify b
rm "b/objects/$sum/pipe"
mkdir "b/objects/$sum/src/.GIT"
run bundle verify b
rmdir "b/objects/$sum/src/.GIT"
printf x > "b/objects/$sum/a\\b"
run bundle verify b
rm "b/objects/$sum/a\\b"
chmod 000 "b/objects/$sum/Kamotsu.toml"
run bundle verify b
chmod 644 "b/objects/$sum/Kamotsu.toml"
chmod 000 "b/objects/$sum/src"
run bundle verify b
chmod 755 "b/objects/$sum/src"

# Manifests. good TEXT  The tables that every package needs, and more text.
language=0.1.0
good() {
    manifest "[package]
name = \"a\"
version = \"0.1.0\"
edition = \"2027\"
[toolchain]
makoto = \"$language\"
$1"
}
# newer TEXT  The same for a package in Makoto 0.2.
newer() {
    language=0.2.0
    good "$1"
    language=0.1.0
}
manifest ''
manifest 'a ='
manifest 'a = 1
a = 2'
manifest '[package'
manifest 'package = 1
toolchain = "x"
dependencies = [1]
library = 1.5
verification = true
capabilities = 1979-05-27
generator = [{}]
runtime = 1
other = 2'
manifest '[[package]]
[toolchain]
[[toolchain.makoto]]
[other]
[a.b]'
manifest '[package]
name = "9"
version = "1.0"
edition = "2026"
strict_dependencies = 1
other = 1
[toolchain]
makoto = "1"
proof_profile = 1
x.y = 2'
manifest '[package]
name = "é\"'"'"'\n"
version = 1
[toolchain]
proof_profile = "none"'
manifest 'package.name = "a"
toolchain.makoto = "0.2.0"
toolchain.proof_profile = "saniwa/0.1"'
manifest '[package]
name = "b"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"'
for profile in makoto-linear/3 makoto-linear/4 saniwa/0.2 'a b' ''; do
    good "proof_profile = \"$profile\""
    newer "proof_profile = \"$profile\""
done
language=0.3.0
good ''
good '[library]
modules = ["one"]'
language=0.1.0
good '[dependencies]
b = "../b"
c = {}
d = { path = 1, visibility = 1 }
e = { path = "/e", x = 1 }
f = { path = "", visibility = "public" }
g = { path = "a:b", visibility = "secret\t" }
h = { path = "a\\b" }
i = { path = "a\u0085" }
"j k" = { path = "../j" }
l = { registry = "m" }
m = { registry = "m m", version = "1.q", other = 1 }
n = { registry = 1, version = [] }
[dependencies.o]
version = "'"'"'"'
good '[dependencies]
b.path = "../b"
b.version = "1"'
manifest '[package]
name = "a"
version = "0.1.0"
edition = "2027"
strict_dependencies = true
[toolchain]
makoto = "0.1.0"
[dependencies]
b = { path = "../b", visibility = "none" }
c = { path = "../b", visibility = "public", version = "1" }'
good '[library]'
good '[library]
modules = []
x = 1'
good '[library]
modules = 1'
good '[library]
modules = ["a", 1, ["b"], { c = 1 }, 1.0, true, 1979-05-27]'
good '[library]
modules = ["main", "a", "a", "_", "1", "MAIN", "a b", "é"]'
good '[library]
modules = ["main"]'
good '[[library.modules]]
x = 1'
good '[generator]'
good '[generator]
tool = "/a"
tool_sha256 = "x"
inputs = 1
inputs_sha256 = 1
outputs = []
more = 1'
good "[generator]
tool = \"tools/a\"
tool_sha256 = \"$S\"
inputs = [\"in\", \"in\", \"a/.b\", \"a//b\", 1]
inputs_sha256 = \"$S\"
outputs = [\"x\", \"src/a.mkt\", \"src/a/b.mkt\", \"src/.mkt\", \"src/é.mkt\", \"../a\"]"
good "[generator]
tool = \"tools/a\"
tool_sha256 = \"$S\"
inputs = [\"in\", \"IN\", \"tools/a\"]
inputs_sha256 = \"$S\"
outputs = [\"src/a.mkt\", \"src/A.mkt\", \"src/a.spec.mkt\"]"
good '[verification]
memory_safety = "required"
arithmetic_safety = "optional"
functional_correctness = 1
concurrency_safety = "a\"b"
verified_dependencies = false
verified_codegen = "x"
allow_unproven_assumptions = 1
more = 1'
good '[capabilities]
io = 1
alloc = true
hw = 1
IO = true
more = 1'
newer '[capabilities]
io = 1
alloc = true
hw = 1
IO = true
"a b" = 1'
good '[runtime]
workers = 1'
newer '[runtime]
workers = 1
more = 1'
newer '[runtime]
workers = -1
task_stack_kib = 63
max_handles = 16777217
[capabilities]
thread = true'
newer '[runtime]
workers = "1"
task_stack_kib = 8193
max_handles = 127
[capabilities]
fs = true
time = false'
newer '[library]
modules = ["one"]
[runtime]'
run --message-format json bundle verify b

# What a source object can hold.
library a one
rm t/a/Kamotsu.toml
pack '[edges.a]' '' a
run bundle verify b
printf 'a\377b' > t/a/Kamotsu.toml
pack '[edges.a]' '' a
run bundle verify b
library a one
rm -r t/a/src
pack '[edges.a]' '' a
run bundle verify b
# object PATH...  A package a that also has these files.
object() {
    library a one
    for path in "$@"; do
        mkdir -p "t/a/$(dirname "$path")"
        printf x > "t/a/$path"
    done
    pack '[edges.a]' '' a
    run bundle verify b
}
object src/two/three.mkt src/1a.mkt
object src/1a.mkt
object src/1a.mkt src/b-c.spec.mkt src/.mkt src/a.b.mkt
object src/two.MKT
object src/é.mkt
object src/two.mkt/x
object src/a:b.mkt
object "src/$(printf 'a\tb').mkt"
object proofs/x.proof
object proofs/one/one.proof proofs/one/@example0.proof proofs/1/a.proof proofs/a/b-c.proof
object proofs/one/a.PROOF
object proofs/one/a.proof/x
object Kamotsu.lock/x
object Kotowari.toml/x
rm -rf t
library a one
mv t/a/src t/a/Src
pack '[edges.a]' '' a
run bundle verify b
library a one
printf x > t/a/proofs
pack '[edges.a]' '' a
run bundle verify b
rm t/a/proofs
mv t/a/Kamotsu.toml t/a/kamotsu.toml
pack '[edges.a]' '' a
run bundle verify b
good "[library]
modules = [\"one\"]
[generator]
tool = \"tools/a\"
tool_sha256 = \"$S\"
inputs = [\"in\"]
inputs_sha256 = \"$S\"
outputs = [\"src/one.mkt\"]"
mkdir t/a/tools
printf x > t/a/tools/a
pack '[edges.a]' '' a
run bundle verify b

# Graphs. The packages a, b, c and d and the text of their edges.
to_b='[dependencies]
b = { path = "../b" }
'
library a one "$to_b"
library b two
pack '[edges.a]

[edges.b]' '' a b
run bundle verify b
pack '[edges.a]
b = "../b"

[edges.b]
a = "../a"' '' a b
run bundle verify b
pack '[edges.a]
b = "./../b"

[edges.b]' '' a b
run bundle verify b
library b two '[dependencies]
c = { path = "../c" }
'
library c three '[dependencies]
a = { path = "../a" }
'
pack '[edges.a]
b = "../b"

[edges.b]
c = "../c"

[edges.c]
a = "../a"' '' a b c
run bundle verify b
library c three
printf x >> "t/c/Kamotsu.toml"
pack '[edges.a]
b = "../b"

[edges.b]
c = "../c"

[edges.c]' '' a b c
run bundle verify b
library c three 'x = 1
'
pack '[edges.a]
b = "../b"

[edges.b]
c = "../c"

[edges.c]' '' a b c
run bundle verify b
run --message-format json bundle verify b
library c three
sed 's/"0.1.0"$/"0.3.0"/' t/c/Kamotsu.toml > t/x
mv t/x t/c/Kamotsu.toml
pack '[edges.a]
b = "../b"

[edges.b]
c = "../c"

[edges.c]' '' a b c
run bundle verify b
library c three
sed 's/^makoto = .*/makoto = "0.2.0"/' t/c/Kamotsu.toml > t/x
mv t/x t/c/Kamotsu.toml
pack '[edges.a]
b = "../b"

[edges.b]
c = "../c"

[edges.c]' '' a b c
run bundle verify b
sed 's/^makoto = .*/makoto = "1.0.0"  # é/' t/c/Kamotsu.toml > t/x
mv t/x t/c/Kamotsu.toml
pack '[edges.a]
b = "../b"

[edges.b]
c = "../c"

[edges.c]' '' a b c
run bundle verify b
library c three
sed '/library/,$d' t/c/Kamotsu.toml > t/x
mv t/x t/c/Kamotsu.toml
pack '[edges.a]
b = "../b"

[edges.b]
c = "../c"

[edges.c]' '' a b c
run bundle verify b
for path in ../../b b ../b/../c '../../../b' '../é'; do
    library a one "[dependencies]
b = { path = \"$path\" }
"
    library b two
    pack "[edges.a]
b = \"$path\"

[edges.b]" '' a b
    note "path $path"
    run bundle verify b
done
library a one "$to_b"
library c three
pack '[edges.a]
b = "../b"

[edges.b]

[edges.c]' '' a b c
run bundle verify b
library b one
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
library b two
rm t/b/src/two.mkt
printf x > t/b/src/two.spec.mkt
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
library b two
printf x > t/b/src/four.mkt
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
library b two
mkdir -p t/a/proofs/two
printf x > t/a/proofs/two/x.proof
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
rm -r t/a/proofs
library b two
mkdir -p t/b/proofs/six
printf x > t/b/proofs/six/x.proof
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
rm -r t/b/proofs
# On most Macs two such paths fit only into two packages.
library b One
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
library b two
printf x > t/a/src/two.mkt
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
library a one "$to_b"
sed '/library/,/modules/d' t/a/Kamotsu.toml > t/x
mv t/x t/a/Kamotsu.toml
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
printf x > t/a/src/lib.mkt
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b
run --message-format json bundle verify b

# Registry edges.
library a one '[dependencies]
b = { registry = "m", version = "^0.1" }
'
library b two
pack '[edges.a.b]
registry = "m"
version = "^0.1"

[edges.b]' 'root_requirement = "*"

[registry.versions]
a = "0.1.0"
b = "0.1.1"' a b
run bundle verify b
pack '[edges.a.b]
registry = "m"
version = "^0.1.0"

[edges.b]' 'root_requirement = "*"

[registry.versions]
a = "0.1.0"
b = "0.1.0"' a b
run bundle verify b
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run bundle verify b

# Editable locks belong to a checkout and not to a bundle.
library a one
library b two
rm -rf b
mkdir b
printf 'format = 3\nroot = "a"\neditable = ["a"]\n%s\n\n[edges.a]\nb = { registry = "m", version = "1" }\n\n[edges.b]\n\n[registry]\nname = "m"\nindex_digest = "%s"\n\n[registry.versions]\nb = "1.0.0"\n' \
    "$(pin b "$S")" "$D" > b/Kamotsu.sources.lock
run bundle verify b
for change in 's/\["a"\]/["b"]/' 's/\["a"\]/["a", "a"]/' 's/\["a"\]/["a", "b"]/' 's/\["a"\]/["a", "c"]/' 's/{ .* }/"..\/b"/' \
    's/^b = {/c = {/' '/^b = {/d' 's/^index.*/&\nroot_requirement = "1"/' 's/{ registry = "m", version = "1" }/{registry = "m", version = "1"}/' \
    's/registry = "m"/registry = "n"/' 's/version = "1"/version = "2"/' 's/format = 3/format = 2/'; do
    mkdir c
    awk -v change="$change" 'BEGIN { split(change, p, "/") } { print }' b/Kamotsu.sources.lock | sed "$change" | awk '{ gsub(/\\n/, "\n"); print }' > c/Kamotsu.sources.lock
    note "change $change"
    run bundle verify c
    rm -r c
done

# Exports. The packages a and b are valid, and b has files that no compiler
# reads.
rm -rf b
run bundle export new
library a one "[dependencies]
b = { path = \"./.././b/.\" }
"
library b two
mkdir -p t/b/docs/deep t/b/.github
printf 'a\0b' > t/b/docs/deep/data.bin
: > t/b/.github/empty
printf x > "t/b/docs/a b.txt"
printf x > t/b/docs/a
printf x > t/b/docs/a.x
pack '[edges.a]
b = "./.././b/."

[edges.b]' '' a b
run --package b bundle export out
files out
run --package b bundle export out
run --package out bundle export again
if diff -r b out && diff -r b again; then note 'Both exports equal the bundle'; else note 'The exports differ from the bundle'; fi
run --message-format json --package b bundle export made/on/the/way/
run --message-format json --package b bundle export made/on/the/way
run --package b/ bundle export "$PWD/absolute"
cd b
run bundle export ../beside
run bundle export objects/inside
rm -r objects/inside
cd "$work"
run --package b bundle export file
run --package b bundle export link
run --package b bundle export link/inside
run --package b bundle export file/inside
run --package b bundle export empty/../dots
mkdir closed
chmod 500 closed
run --package b bundle export closed/new
chmod 700 closed
run --package absent bundle export new
run --package empty bundle export new
printf x > b/Kamotsu.toml
run --package b bundle export new
rm b/Kamotsu.toml
printf x > b/Kamotsu.lock
printf x > b/more
run --package b bundle export new
files new
rm -r new
printf x > "b/objects/$(sealed t/a)/new"
run --package b bundle export new
rm "b/objects/$(sealed t/a)/new"
rm -r "b/objects/$(sealed t/b)"
run --package b bundle export new
library a one
pack '[edges.a]
b = "../b"

[edges.b]' '' a b
run --package b bundle export new
# The registry selection and an object that two packages could share.
library a one '[dependencies]
b = { registry = "m", version = "^0.1" }
'
pack '[edges.a.b]
registry = "m"
version = "^0.1"

[edges.b]' 'root_requirement = "*"

[registry.versions]
a = "0.1.0"
b = "0.1.0"' a b
run --package b bundle export chosen
show chosen/Kamotsu.sources.lock
note "Entries:" *
