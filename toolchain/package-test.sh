#!/bin/sh
# Exercise package resolution, source locks and both paths to generated C.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
package=${2:?supply the path to makoto-package}
checked=${3:-$(dirname "$package")/makoto-checked}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    printf 'Package test failed (%s)\n' "$1" >&2
    exit 1
}

# Resolution and lock failures must never release a partial stream.
reject() {
    label=$1
    expected=$2
    shift 2
    code=0
    "$package" "$@" > "$tmp/rejected" 2> "$tmp/error" || code=$?
    [ "$code" -eq "$expected" ] || fail "$label, $1 returned $code"
    [ ! -s "$tmp/rejected" ] || fail "$label, $1 wrote output"
}

invalid() {
    reject "$1" 1 source "$app"
    reject "$1" 1 lock "$app"
}

stale() {
    reject "$1" 1 locked "$app" "$2"
    reject "$1" 1 build-locked "$app" "$2"
    reject "$1" 1 build-checked-locked "$app" "$2"
}

tree="$tmp/source tree"
app="$tree/app"
mid="$tree/mid"
leaf="$tree/leaf"
for name in app mid leaf; do
    mkdir -p "$tree/$name/src"
    cat > "$tree/$name/Kamotsu.toml" <<TOML
[package]
name = "$name"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
TOML
done
cat >> "$app/Kamotsu.toml" <<'TOML'
[dependencies]
mid = { path = "../mid" }
TOML
cat >> "$mid/Kamotsu.toml" <<'TOML'
[library]
modules = ["calc", "offset"]
[dependencies]
leaf = { path = "../leaf" }
TOML
cat >> "$leaf/Kamotsu.toml" <<'TOML'
[library]
modules = ["base"]
TOML
cat > "$app/src/main.mkt" <<'MKT'
mod local;
// Imported library modules follow local declarations.
fn main() uses io {
    print_uint(calc::answer() + local::bonus());
    println();
}
MKT
echo 'pub fn bonus() -> u64 { return 1; }' > "$app/src/local.mkt"
echo 'pub fn answer() -> u64 { return base::value() + offset::unit(); }' > "$mid/src/calc.mkt"
echo 'pub fn unit() -> u64 { return 1; }' > "$mid/src/offset.mkt"
cat > "$leaf/src/base.mkt" <<'MKT'
pub fn value() -> u64 { return BASE; }
fn scratch() uses alloc { let data: Vec<u8> = vec_new(); }
MKT
cat > "$leaf/src/base.spec.mkt" <<'MKT'
const BASE: u64 = 40;
pub fn value() -> u64
    ensures result == 40;
example value() admits 40;
example value() forbids 0;
MKT

# An independent framing of the local and synthesized declarations.
{
    sed -n '1,2p' "$app/src/main.mkt"
    printf 'mod calc;\nmod offset;\nmod base;\n'
    sed '1,2d' "$app/src/main.mkt"
    for module in app/src/local mid/src/calc mid/src/offset leaf/src/base; do
        printf '\n#file %s\n' "${module##*/}"
        cat "$tree/$module.mkt"
    done
    printf '\n#spec base\n'
    cat "$leaf/src/base.spec.mkt"
} > "$tmp/expected"
"$package" source "$app" > "$tmp/input"
cmp "$tmp/expected" "$tmp/input"
"$package" lock "$app" > "$tmp/pin"
"$package" freeze "$app" "$tmp/new pin" > "$tmp/output"
[ ! -s "$tmp/output" ] || fail 'freeze wrote stdout'
cmp "$tmp/pin" "$tmp/new pin"
"$package" locked "$app" "$tmp/new pin" > "$tmp/reopened"
"$package" source "$app" > "$tmp/original"
cmp "$tmp/reopened" "$tmp/original"
reject freeze-existing 1 freeze "$app" "$tmp/new pin"
cmp "$tmp/new pin" "$tmp/pin"
printf 'existing\n' > "$tmp/reserved"
reject freeze-preserve 1 freeze "$app" "$tmp/reserved"
printf 'existing\n' | cmp - "$tmp/reserved"
ln -s missing-pin "$tmp/dangling-pin"
reject freeze-symlink 1 freeze "$app" "$tmp/dangling-pin"
[ ! -e "$tmp/missing-pin" ] || fail 'followed dangling pin'
reject freeze-invalid 1 freeze "$tmp/absent" "$tmp/missing-pin"
[ ! -e "$tmp/missing-pin" ] || fail 'unresolved input created a pin'
reject freeze-missing-path 2 freeze "$app"
reject freeze-extra 2 freeze "$app" "$tmp/unused" extra
# SHA-256 of the v1 NUL-delimited records, computed independently.
echo 'makoto-seed/1 sha256:7e95da44788a856a308a51addf59de893c3c1b3ef781bec72f649280285a8630' | cmp - "$tmp/pin"
"$package" locked "$app" "$tmp/pin" > "$tmp/locked"
cmp "$tmp/input" "$tmp/locked"
# An explicit Lean profile, in the root or in a dependency, has no producer
# here. Every command must stop without output, also against the earlier lock.
for owner in "$app" "$leaf"; do
    cp "$owner/Kamotsu.toml" "$tmp/unprofiled"
    for profile in saniwa/0.2 saniwa/0.1; do
        sed "s|^makoto = .*|&\\
proof_profile = \"$profile\"|" "$tmp/unprofiled" > "$owner/Kamotsu.toml"
        grep -q "^proof_profile = \"$profile\"" "$owner/Kamotsu.toml" || fail 'profile fixture'
        invalid "requested $profile"
        reject "requested $profile" 1 build "$app"
        reject "requested $profile" 1 build-checked "$app"
        stale "requested $profile" "$tmp/pin"
    done
    cp "$tmp/unprofiled" "$owner/Kamotsu.toml"
done
"$package" locked "$app" "$tmp/pin" | cmp - "$tmp/input"
"$compiler" < "$tmp/input" > "$tmp/standalone.c"
"$package" build "$app" > "$tmp/build.c"
"$package" build-locked "$app" "$tmp/pin" > "$tmp/locked.c"
cmp "$tmp/standalone.c" "$tmp/build.c"
cmp "$tmp/standalone.c" "$tmp/locked.c"
"${CC:-cc}" -std=c11 -O2 "$tmp/locked.c" -o "$tmp/program"
"$tmp/program" > "$tmp/output"
echo 42 | cmp - "$tmp/output"

# Both checked routes must run the same translation as the separate
# compiler on the original input. The pin covers transitive contracts.
reject checked-missing-lock 2 build-checked-locked "$app"
reject checked-extra-lock 2 build-checked "$app" "$tmp/pin"
reject checked-extra 2 build-checked-locked "$app" "$tmp/pin" extra
reject checked-missing-source 1 build-checked "$tmp/absent"
"$checked" < "$tmp/input" > "$tmp/standalone-checked.c"
"$package" build-checked "$app" > "$tmp/checked.c"
"$package" build-checked-locked "$app" "$tmp/pin" > "$tmp/locked-checked.c"
cmp "$tmp/standalone-checked.c" "$tmp/checked.c"
cmp "$tmp/checked.c" "$tmp/locked-checked.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/checked.c" -o "$tmp/checked"
"$tmp/checked" > "$tmp/checked.out"
cmp "$tmp/output" "$tmp/checked.out"
cp "$leaf/src/base.spec.mkt" "$tmp/base.spec"
sed 's/result == 40/result == 41/' "$tmp/base.spec" > "$leaf/src/base.spec.mkt"
reject changed-contract 1 build-checked-locked "$app" "$tmp/pin"
"$package" freeze "$app" "$tmp/false.pin"
"$package" build-checked-locked "$app" "$tmp/false.pin" > "$tmp/false.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/false.c" -o "$tmp/false"
rc=0
"$tmp/false" > "$tmp/false.out" 2> "$tmp/false.err" || rc=$?
[ "$rc" = 101 ] && [ ! -s "$tmp/false.out" ] || fail "unchecked contract ($rc)"
mv "$tmp/base.spec" "$leaf/src/base.spec.mkt"

# Moving the package tree preserves the lock. Every contributing file
# must change it, even when only a comment changes.
cp -R "$tree" "$tmp/moved"
"$package" locked "$tmp/moved/app" "$tmp/pin" > "$tmp/relocated"
cmp "$tmp/input" "$tmp/relocated"
# Imports also have to be synthesized at offset zero when the binary has
# no local module declarations.
echo 'fn main() uses io { print_uint(calc::answer()); }' > "$tmp/moved/app/src/main.mkt"
"$package" source "$tmp/moved/app" > "$tmp/no-locals"
sed -n '1,3p' "$tmp/no-locals" > "$tmp/imports"
printf 'mod calc;\nmod offset;\nmod base;\n' | cmp - "$tmp/imports"
"$package" build "$tmp/moved/app" > "$tmp/no-locals.c"

for file in "$tree"/*/Kamotsu.toml "$tree"/*/src/*.mkt; do
    cp "$file" "$tmp/save"
    case "$file" in
        *.toml) echo '# drift' >> "$file" ;;
        *.mkt) echo '// drift' >> "$file" ;;
    esac
    "$package" lock "$app" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/pin"; then fail "lock missed $file"; fi
    stale "$file" "$tmp/pin"
    mv "$tmp/save" "$file"
done
stale missing "$tmp/missing"
for edit in 's|seed/1|seed/2|' 's/:7/:0/' 's/$/x/'; do
    sed "$edit" "$tmp/pin" > "$tmp/bad"
    stale "$edit" "$tmp/bad"
done
printf '%s' "$(cat "$tmp/pin")" > "$tmp/bad"
stale truncated "$tmp/bad"

# Only the leaf needs alloc. Every ancestor must allow it.
for dir in "$app" "$mid" "$leaf"; do
    mv "$dir/Kamotsu.toml" "$tmp/save"
    sed 's/alloc = true/alloc = false/' "$tmp/save" > "$dir/Kamotsu.toml"
    invalid "denied alloc at $dir"
    mv "$tmp/save" "$dir/Kamotsu.toml"
done

replace() {
    mv "$2" "$tmp/save"
    sed "$3" "$tmp/save" > "$2"
    invalid "$1"
    mv "$tmp/save" "$2"
}
replace root-io "$app/Kamotsu.toml" 's/io = true/io = false/'
replace unsafe-path "$app/Kamotsu.toml" 's|../mid|../mid/../mid|'
replace registry "$app/Kamotsu.toml" 's|{ path = .*|"0.1.0"|'
replace name-mismatch "$leaf/Kamotsu.toml" 's/"leaf"/"other"/'
replace binary-dependency "$leaf/Kamotsu.toml" '/^\[library\]/d; /^modules =/d'
replace empty-companion "$leaf/src/base.spec.mkt" 'd'
replace missing-module "$app/src/main.mkt" 's/mod local;/mod missing;/'

append() {
    cp "$2" "$tmp/save"
    printf '%s\n' "$3" >> "$2"
    invalid "$1"
    mv "$tmp/save" "$2"
}
append cycle "$leaf/Kamotsu.toml" '[dependencies]
mid = { path = "../mid" }'
append frame-injection "$mid/src/calc.mkt" '#file injected'
append ungranted-net "$app/src/local.mkt" 'fn f() uses net {}'
append unknown-effect "$app/src/local.mkt" 'fn f() uses network {}'
append unknown-attribute "$app/src/local.mkt" '#[unknown] fn f() {}'
append wrong-linear "$app/src/local.mkt" '#[linear] fn f() {}'
append wrong-alloc-attr "$app/src/local.mkt" '#[err_only_on_alloc_failure] struct Foo {}'
append injected-spec "$app/src/local.mkt" '#spec injected'
append companion-effect "$leaf/src/base.spec.mkt" 'fn scratch() uses alloc, fs;'
for file in "$app/src/main.spec.mkt" "$app/src/main.proof.mkt" "$leaf/src/base.proof.mkt"; do
    echo '// unsupported companion' > "$file"
    invalid "$file"
    rm "$file"
done
# Keep imports in the proof companion verbatim. Incomplete imports,
# imports without a lemma and frame substitutions cannot stand alone.
proof="$mid/src/calc.proof.mkt"
printf 'pub fn answer() -> u64;\n' > "$mid/src/calc.spec.mkt"
printf 'pub lemma one() {}\npub lemma two() {}\n' > "$leaf/src/base.proof.mkt"
printf 'use base::one;\nuse base::two;\npub lemma pair() {}\n' > "$proof"
"$package" lock "$app" > "$tmp/proof.lock"
"$package" locked "$app" "$tmp/proof.lock" > "$tmp/proof.stream"
grep -Fqx '#proof calc' "$tmp/proof.stream"
grep -Fqx 'use base::one;' "$tmp/proof.stream"
grep -Fqx 'use base::two;' "$tmp/proof.stream"
printf 'use base::changed;\npub lemma pair() {}\n' > "$proof"
stale changed-import "$tmp/proof.lock"
for bad in 'use base::one;' 'use base; lemma x() {}' 'use base::one lemma x() {}' \
    'use base::*; lemma x() {}' 'use base::one; #file forged'; do
    printf '%s\n' "$bad" > "$proof"
    invalid "$bad"
done
rm "$proof" "$mid/src/calc.spec.mkt" "$leaf/src/base.proof.mkt"
mv "$leaf/src/base.spec.mkt" "$tmp/save"
stale removed-companion "$tmp/pin"
ln -s base.mkt "$leaf/src/base.spec.mkt"
invalid symlink-companion
rm "$leaf/src/base.spec.mkt"
mv "$tmp/save" "$leaf/src/base.spec.mkt"

"$package" locked "$app" "$tmp/pin" > "$tmp/restored"
cmp "$tmp/input" "$tmp/restored"
reject missing-lock 2 locked "$app"
reject extra-lock 2 source "$app" "$tmp/pin"
reject unknown-command 2 fetch "$app"
oversized=$(awk 'BEGIN { for (i=0;i<4097;i++) printf "x" }')
reject long-argument 2 source "$app" "$oversized"
reject long-extra 2 locked "$app" "$tmp/pin" "$oversized"

# Standalone libraries can compile and run their own tests. They must not
# silently ignore a real main module, or emit it as part of the library.
cp "$mid/src/calc.mkt" "$tmp/initial-calc"
cat >> "$mid/src/calc.mkt" <<'MKT'
#[test]
fn library_test() uses io {
    assert answer() == 41;
    print_str("library test ran");
}
MKT
"$package" lock "$mid" > "$tmp/lib.lock"
"$package" locked "$mid" "$tmp/lib.lock" > "$tmp/library"
printf 'mod calc;\nmod offset;\nmod base;\nfn main() {}\n' > "$tmp/header"
sed -n '1,4p' "$tmp/library" | cmp - "$tmp/header"
"$package" build-locked "$mid" "$tmp/lib.lock" > "$tmp/lib.c"
"$compiler" < "$tmp/library" > "$tmp/standalone.c"
cmp "$tmp/lib.c" "$tmp/standalone.c"
"$package" build-checked-locked "$mid" "$tmp/lib.lock" > "$tmp/lib-checked.c"
"$checked" < "$tmp/library" > "$tmp/lib-reference.c"
cmp "$tmp/lib-checked.c" "$tmp/lib-reference.c"
"${CC:-cc}" -std=c11 -O2 -DMAKOTO_TEST "$tmp/lib.c" -o "$tmp/lib"
"$tmp/lib" > "$tmp/output"
printf 'library test ran' | cmp - "$tmp/output"
echo 'fn main() {}' > "$mid/src/main.mkt"
reject mixed-root 1 source "$mid"
rm "$mid/src/main.mkt"
stale_library() {
    cp "$1" "$tmp/original"
    printf '// drift\n' >> "$1"
    reject "drift in $1" 1 build-locked "$mid" "$tmp/lib.lock"
    reject "drift in $1" 1 build-checked-locked "$mid" "$tmp/lib.lock"
    mv "$tmp/original" "$1"
}
stale_library "$mid/src/calc.mkt"
stale_library "$leaf/src/base.spec.mkt"

# A direct edge and a transitive edge can select the same package. Its
# modules must appear exactly once, after all consumers, in both orders.
mv "$tmp/initial-calc" "$mid/src/calc.mkt"
cp "$app/Kamotsu.toml" "$tmp/binary"
echo 'leaf = { path = "../leaf" }' >> "$app/Kamotsu.toml"
"$package" source "$app" > "$tmp/shared"
cmp "$tmp/input" "$tmp/shared"
stale added-edge "$tmp/pin"
sed '/^mid = /i\
leaf = { path = "../leaf" }
' "$tmp/binary" > "$app/Kamotsu.toml"
"$package" source "$app" > "$tmp/shared"
cmp "$tmp/input" "$tmp/shared"

# A genuine diamond, with one more dependency below the shared node.
# Test both a sibling layout and a nested vendor directory.
cp "$tmp/binary" "$app/Kamotsu.toml"
right="$tree/right"
bottom="$tree/bottom"
mkdir -p "$right/src" "$bottom/src"
sed 's/name = "mid"/name = "right"/;s/"calc", "offset"/"other"/' "$mid/Kamotsu.toml" > "$right/Kamotsu.toml"
sed 's/name = "leaf"/name = "bottom"/;s/"base"/"ultimate"/' "$leaf/Kamotsu.toml" > "$bottom/Kamotsu.toml"
echo 'right = { path = "../right" }' >> "$app/Kamotsu.toml"
printf '[dependencies]\nbottom = { path = "../bottom" }\n' >> "$leaf/Kamotsu.toml"
sed -n '2p' "$leaf/src/base.mkt" > "$bottom/src/ultimate.mkt"
echo 'pub fn zero() -> u64 { return 0; }' >> "$bottom/src/ultimate.mkt"
echo 'pub fn value() -> u64 { return BASE + ultimate::zero(); }' > "$leaf/src/base.mkt"
echo 'pub fn second() -> u64 { return base::value(); }' > "$right/src/other.mkt"
cat > "$app/src/main.mkt" <<'MKT'
mod local;
fn main() uses io {
    print_uint(calc::answer() + local::bonus() + other::second());
}
MKT
diamond() {
    "$package" lock "$1" > "$tmp/graph.lock"
    "$package" locked "$1" "$tmp/graph.lock" > "$tmp/graph"
    sed -n 's/^#file //p' "$tmp/graph" > "$tmp/modules"
    printf '%s\n' local calc offset other base ultimate | cmp - "$tmp/modules"
    "$package" build-locked "$1" "$tmp/graph.lock" > "$tmp/graph.c"
    "${CC:-cc}" -std=c11 -O2 "$tmp/graph.c" -o "$tmp/program"
    "$tmp/program" > "$tmp/output"
    printf '82' | cmp - "$tmp/output"
}
diamond "$app"
cp "$tmp/graph.lock" "$tmp/shared.lock"
cp "$tmp/graph" "$tmp/shared.stream"

# Independent v1 framing. Each manifest binds all outgoing edges and
# the shared subtree contributes exactly one copy of its sources.
log_file() {
    cat "$1"
    printf '\000'
}
log_module() {
    printf '%s\000' "$2"
    log_file "$1/src/$2.mkt"
    if [ -f "$1/src/$2.spec.mkt" ]; then
        log_file "$1/src/$2.spec.mkt"
    else
        printf '\000'
    fi
}
{
    printf 'makoto.seed.sources.v1\000'
    log_file "$app/Kamotsu.toml"
    log_file "$app/src/main.mkt"
    log_module "$app" local
    log_file "$mid/Kamotsu.toml"
    log_module "$mid" calc
    log_module "$mid" offset
    log_file "$right/Kamotsu.toml"
    log_module "$right" other
    log_file "$leaf/Kamotsu.toml"
    log_module "$leaf" base
    log_file "$bottom/Kamotsu.toml"
    log_module "$bottom" ultimate
} > "$tmp/bytes"
if command -v sha256sum >/dev/null 2>&1; then
    sum=$(sha256sum < "$tmp/bytes")
else
    sum=$(shasum -a 256 < "$tmp/bytes")
fi
printf 'makoto-seed/1 sha256:%s\n' "${sum%% *}" | cmp - "$tmp/shared.lock"
cp -R "$tree" "$tmp/relocated-tree"
"$package" locked "$tmp/relocated-tree/app" "$tmp/shared.lock" > "$tmp/relocated-graph"
cmp "$tmp/shared.stream" "$tmp/relocated-graph"
mkdir -p "$tmp/nested/vendor"
cp -R "$app/src" "$tmp/nested/"
cp -R "$mid" "$right" "$leaf" "$bottom" "$tmp/nested/vendor/"
sed 's|path = "../|path = "vendor/|g' "$app/Kamotsu.toml" > "$tmp/nested/Kamotsu.toml"
diamond "$tmp/nested"
cmp "$tmp/shared.stream" "$tmp/graph"
reject changed-routes 1 locked "$tmp/nested" "$tmp/shared.lock"

# Two spellings reach the same library after cancelling leading
# parents against named directories and retaining any remaining parents.
layout="$tmp/relative"
deep="$layout/work/clients/app"
mkdir -p "$deep/vendor" "$layout/group" "$layout/lib"
cp -R "$app/src" "$deep/"
cp -R "$mid" "$deep/vendor/"
cp -R "$right" "$layout/group/"
cp -R "$leaf" "$bottom" "$layout/lib/"
sed 's|../mid|vendor/mid|;s|../right|../../../group/right|' "$app/Kamotsu.toml" > "$deep/Kamotsu.toml"
sed 's|../leaf|../../../../../lib/leaf|' "$mid/Kamotsu.toml" > "$deep/vendor/mid/Kamotsu.toml"
sed 's|../leaf|../../lib/leaf|' "$right/Kamotsu.toml" > "$layout/group/right/Kamotsu.toml"
diamond "$deep"
cmp "$tmp/shared.stream" "$tmp/graph"
reject changed-relative-routes 1 locked "$deep" "$tmp/shared.lock"
sed 's|../../lib/leaf|../../lib/../lib/leaf|' "$layout/group/right/Kamotsu.toml" > "$tmp/noncanonical"
mv "$tmp/noncanonical" "$layout/group/right/Kamotsu.toml"
reject embedded-parent 1 lock "$deep"
reject embedded-parent 1 source "$deep"

# Every input of the graph is bound to its lock, including the shared
# subtree, and every path to that subtree has to allow its alloc use.
for file in "$tree"/*/Kamotsu.toml "$tree"/*/src/*.mkt; do
    cp "$file" "$tmp/original"
    case "$file" in
        *.toml) echo '# edge changed' >> "$file" ;;
        *) echo '// source changed' >> "$file" ;;
    esac
    stale "$file" "$tmp/shared.lock"
    mv "$tmp/original" "$file"
done
for dir in "$mid" "$right" "$leaf" "$bottom"; do
    replace "denied shared alloc at $dir" "$dir/Kamotsu.toml" 's/alloc = true/alloc = false/'
done
# Grants cover every path through the diamond, even for private
# functions and declarations in an interface. The source lock records
# the untouched declarations whether or not the backend supports them.
for dir in "$app" "$mid" "$right" "$leaf" "$bottom"; do
    cp "$dir/Kamotsu.toml" "$dir/original"
    awk '{print} /^\[capabilities\]$/ {print "net = true\ntime = true\nthread = true\nrand = true"}' \
        "$dir/original" > "$dir/Kamotsu.toml"
done
stale new-grants "$tmp/shared.lock"
cp "$bottom/src/ultimate.mkt" "$tmp/old-ultimate"
printf '%s\n' 'fn private_effect() uses net, time, thread, rand {}' >> "$bottom/src/ultimate.mkt"
"$package" lock "$app" > "$tmp/host.lock"
"$package" locked "$app" "$tmp/host.lock" > "$tmp/host.stream"
grep -Fqx 'fn private_effect() uses net, time, thread, rand {}' "$tmp/host.stream"
for cap in net time thread rand; do
    for dir in "$app" "$mid" "$right" "$leaf" "$bottom"; do
        replace "denied $cap at $dir" "$dir/Kamotsu.toml" "s/^$cap = true/$cap = false/"
    done
    replace "omitted $cap" "$right/Kamotsu.toml" "/^$cap = /d"
done
mv "$tmp/old-ultimate" "$bottom/src/ultimate.mkt"
cat > "$bottom/src/ultimate.spec.mkt" <<'MKT'
#[linear]
pub struct Listener { id: u64 }
pub fn connect() uses net, time, thread, rand;
#[err_only_on_alloc_failure]
pub fn append() -> Result<(), AllocError> uses alloc;
MKT
stale moved-effects "$tmp/host.lock"
"$package" lock "$app" > "$tmp/interface.lock"
"$package" locked "$app" "$tmp/interface.lock" > "$tmp/interface.stream"
grep -Fqx '#[linear]' "$tmp/interface.stream"
grep -Fqx '#[err_only_on_alloc_failure]' "$tmp/interface.stream"
for cap in net time thread rand; do
    replace "interface denied $cap on right" "$right/Kamotsu.toml" "s/^$cap = true/$cap = false/"
done
rm "$bottom/src/ultimate.spec.mkt"
for dir in "$app" "$mid" "$right" "$leaf" "$bottom"; do
    mv "$dir/original" "$dir/Kamotsu.toml"
done
"$package" locked "$app" "$tmp/shared.lock" > "$tmp/restored"
cmp "$tmp/shared.stream" "$tmp/restored"
append indirect-cycle "$bottom/Kamotsu.toml" '[dependencies]
mid = { path = "../mid" }'
cp "$right/src/other.mkt" "$right/src/Local.mkt"
replace module-case "$right/Kamotsu.toml" 's/"other"/"Local"/'
cp "$right/src/other.mkt" "$right/src/local.mkt"
replace module-duplicate "$right/Kamotsu.toml" 's/"other"/"local"/'
replace repeated-local "$app/src/main.mkt" 's/mod local;/mod local; mod local;/'

# Equal bytes or equal version numbers cannot merge distinct locations.
# Case differences in a transitive name are also ambiguous.
cp -R "$leaf" "$tree/copy"
replace copy "$right/Kamotsu.toml" 's|../leaf|../copy|'
sed 's/version = "0.1.0"/version = "0.2.0"/' "$leaf/Kamotsu.toml" > "$tree/copy/Kamotsu.toml"
replace version "$right/Kamotsu.toml" 's|../leaf|../copy|'
sed 's/name = "leaf"/name = "Leaf"/' "$leaf/Kamotsu.toml" > "$tree/copy/Kamotsu.toml"
replace case "$right/Kamotsu.toml" 's|leaf = { path = "../leaf"|Leaf = { path = "../copy"|'
"$package" locked "$app" "$tmp/shared.lock" > "$tmp/restored"
cmp "$tmp/shared.stream" "$tmp/restored"

# Remove the only alloc use before isolating the language-version rule.
# The first path to leaf accepts 0.2, but its second parent uses 0.1.
sed -n '/^pub fn zero/p' "$bottom/src/ultimate.mkt" > "$tmp/pure"
mv "$tmp/pure" "$bottom/src/ultimate.mkt"
old_version() {
    sed 's/makoto = "0.2.0"/makoto = "0.1.0"/; /alloc = true/d' "$1/Kamotsu.toml" > "$tmp/old"
    mv "$tmp/old" "$1/Kamotsu.toml"
}
old_version "$mid"
invalid shared-language-version
old_version "$leaf"
invalid nested-language-version
old_version "$bottom"
"$package" source "$app" > "$tmp/mixed-language"

# The short edge discovers a shared subtree first. A longer path may
# consume the full 16-edge budget, but cannot add a hidden seventeenth.
chain="$tmp/chain"
mkdir -p "$chain/src"
echo 'fn main() {}' > "$chain/src/main.mkt"
sed '/^\[dependencies\]/,$d' "$tmp/binary" > "$chain/Kamotsu.toml"
printf '[dependencies]\nd1 = { path = "d1" }\nd15 = { path = "d15" }\n' >> "$chain/Kamotsu.toml"
i=1
while [ "$i" -le 17 ]; do
    mkdir -p "$chain/d$i/src"
    sed "s/\"bottom\"/\"d$i\"/;s/\"ultimate\"/\"m$i\"/" "$bottom/Kamotsu.toml" > "$chain/d$i/Kamotsu.toml"
    printf 'pub fn f%s() {}\n' "$i" > "$chain/d$i/src/m$i.mkt"
    next=$((i + 1))
    if [ "$i" -lt 16 ]; then
        printf '[dependencies]\nd%s = { path = "../d%s" }\n' "$next" "$next" >> "$chain/d$i/Kamotsu.toml"
    fi
    i=$next
done
"$package" source "$chain" > "$tmp/long"
[ "$(grep -c '^#file ' "$tmp/long")" = 16 ] || fail 'long shared graph'
printf '[dependencies]\nd17 = { path = "../d17" }\n' >> "$chain/d16/Kamotsu.toml"
reject shared-depth 1 lock "$chain"
echo 'Makoto library, dependency graph, lock and build tests passed'
