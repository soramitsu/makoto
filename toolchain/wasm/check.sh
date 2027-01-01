#!/bin/sh
# Check the package generator host: every case of cases.txt, and whole
# packages with their pins, limits and links.
#   check.sh [COMPILER]            (default target/toolchain/makoto-seed)
#   check.sh --programs DIRECTORY  (programs that build.sh already built)
# Run it with makoto-checked too, which also checks indexes and contracts.
# The expected values are those of the WebAssembly specification, of
# the Rust generator tests and of kamotsu from revision 48cecfbf.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
here=$root/toolchain/wasm
fixture=$here/copy.wasm
tmp=$(mktemp -d "${TMPDIR:-/tmp}/wasm-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "${1:-}" = --programs ]; then
    programs=$(CDPATH='' cd "$2" && pwd -P)
else
    programs=$tmp/programs
    sh "$here/build.sh" "${1:-$root/target/toolchain/makoto-seed}" "$programs"
fi
tool=$programs/makoto-wasm

fail() { echo "check.sh: $*" >&2; exit 1; }
sum() { if command -v shasum > /dev/null; then shasum -a 256 "$1"; else sha256sum "$1"; fi | cut -c1-64; }
same() { cmp -s "$1" "$2" || fail "$3"; }

"$programs/makoto-wasm-cases" "$here/cases.txt" || fail "a case differs"

missing='No such file or directory (os error 2)'
case $(uname -s) in
    MINGW*|MSYS*|CYGWIN*)
        export MSYS="${MSYS:+$MSYS }winsymlinks:nativestrict"
        missing='The system cannot find the file specified. (os error 2)' ;;
esac
# The Windows host cannot make symbolic links. Prepare real links alongside
# their destinations so the tests can swap them in while holding the handles.
mkdir "$tmp/test"
(
    cd "$tmp/test"
    mkdir -p decoy aside/stage half/src
    ln -s decoy link-opened
    ln -s ../aside half/link-src
    ln -s ../../aside/stage half/src/link-stage
    "$programs/makoto-wasm-test" || fail "a test of makoto-wasm failed"
)
# The tests renamed directories that were already open and put a link or
# another directory in their place. Only the open ones may have changed.
holds() { [ "$(cat "$tmp/test/$1")" = "$2" ] || fail "a moved directory: $1 is not $2"; }
lists() { [ "$(cd "$tmp/test/$1" && echo *)" = "$2" ] || fail "a moved directory: $1 has $(ls -A "$tmp/test/$1")"; }
holds moved/src/out.mkt second
lists moved/src out.mkt
holds opened/src/out.mkt decoy
lists opened/src out.mkt
holds half/was/out.mkt new
holds aside/out.mkt aside
holds aside/stage/new-0 wrong
lists aside 'out.mkt stage'
lists aside/stage new-0
[ -z "$(find "$tmp/test" -name '.kamotsu-*')" ] || fail "a stage was left"

# A package whose generator copies input.txt to src/out.mkt. The digest of
# the inputs is what `kamotsu generate --inputs-digest` printed for them.
source_text='pub fn answer() -> u8 { 42 }'
input_pin=79eee8332b0e00f0402c240a48600b456a0ad34007088321ea711e7b034a5879
allowed_pin=074538cb41416b1bab064d29cb9b879b3545c2ab8c2ec44abb05dc92fc531a91
package() { # DIRECTORY TOOL INPUT INPUT_PIN OUTPUTS
    mkdir -p "$1/tools"
    cp "$2" "$1/tools/copy.wasm"
    printf '%s\n' "$source_text" > "$1/$3"
    cat > "$1/Kamotsu.toml" <<END
[package]
name = "generated"
version = "1.0.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["out"]
[generator]
tool = "tools/copy.wasm"
tool_sha256 = "$(sum "$2")"
inputs = ["$3"]
inputs_sha256 = "$4"
outputs = [$5]
END
}
says() { # TEXT ARGUMENT ... : the command succeeds and prints the text
    want=$1
    shift
    "$tool" "$@" > "$tmp/out" 2> "$tmp/err" || fail "$* failed: $(cat "$tmp/err")"
    printf '%s\n' "$want" | cmp -s - "$tmp/out" || fail "$* printed: $(cat "$tmp/out")"
}
refuses() { # TEXT ARGUMENT ... : the command fails and names the reason
    want=$1
    shift
    status=0
    "$tool" "$@" > "$tmp/out" 2> "$tmp/err" || status=$?
    [ "$status" = 1 ] || fail "$* ended with status $status"
    grep -qF -- "$want" "$tmp/err" || fail "$* said: $(cat "$tmp/err")"
}

p=$tmp/package
package "$p" "$fixture" input.txt "$input_pin" '"src/out.mkt"'
printf '%s\n' "$source_text" > "$tmp/source"
says "$input_pin" generate "$p" --inputs-digest
[ ! -e "$p/src" ] || fail "--inputs-digest wrote"
refuses "cannot read src/out.mkt: $missing" generate "$p" --check
[ ! -e "$p/src" ] || fail "--check wrote"
says 'reproduced 1 generated sources, updated 1' generate "$p"
same "$p/src/out.mkt" "$tmp/source" "the output is not the input"
says 'checked 1 generated sources' generate "$p" --check
says 'reproduced 1 generated sources, updated 0' generate "$p"
[ "$(ls -A "$p/src")" = out.mkt ] || fail "files are left in src"
echo changed > "$p/src/out.mkt"
chmod 640 "$p/src/out.mkt"
refuses 'generated source src/out.mkt differs from the pinned generator output; run kamotsu generate' generate "$p" --check
says 'reproduced 1 generated sources, updated 1' generate "$p"
same "$p/src/out.mkt" "$tmp/source" "a changed output was kept"
case $(uname -s) in
    MINGW*|MSYS*|CYGWIN*) echo "wasm: the mode of a replaced output was NOT RUN on Windows, where chmod changes nothing" ;;
    *) case $(ls -l "$p/src/out.mkt") in -rw-r-----*) ;; *) fail "the mode of an output changed" ;; esac ;;
esac

# Both pins
echo changed > "$p/input.txt"
refuses "generator input SHA-256 mismatch: expected $input_pin, found " generate "$p"
cp "$tmp/source" "$p/input.txt"
echo changed > "$p/tools/copy.wasm"
refuses "generator tool SHA-256 mismatch for tools/copy.wasm: expected $(sum "$fixture"), found $(sum "$p/tools/copy.wasm")" generate "$p"
same "$p/src/out.mkt" "$tmp/source" "a refused generator wrote"
rm "$p/tools/copy.wasm"
refuses "cannot read tools/copy.wasm: $missing" generate "$p"

# Undeclared names, even of files that exist
p=$tmp/read
package "$p" "$fixture" allowed.txt "$allowed_pin" '"src/out.mkt"'
echo private > "$p/input.txt"
refuses 'generator stopped: undeclared generator read: "input.txt"' generate "$p"
[ ! -e "$p/src" ] || fail "a refused generator made src"
p=$tmp/write
package "$p" "$fixture" input.txt "$input_pin" '"src/allowed.mkt"'
mkdir "$p/src"
echo allowed > "$p/src/allowed.mkt"
echo other > "$p/src/out.mkt"
refuses 'generator stopped: undeclared generator write: "src/out.mkt"' generate "$p"
[ "$(cat "$p/src/allowed.mkt" "$p/src/out.mkt")" = "allowed
other" ] || fail "a refused generator wrote"
LC_ALL=C sed 's|src/out.mkt|../sentinel|' "$fixture" > "$tmp/parent.wasm"
p=$tmp/parent
package "$p" "$tmp/parent.wasm" input.txt "$input_pin" '"src/out.mkt"'
echo original > "$tmp/sentinel"
refuses 'undeclared generator write: "../sentinel"' generate "$p"
[ "$(cat "$tmp/sentinel")" = original ] || fail "a file above the package changed"
p=$tmp/missing
package "$p" "$fixture" input.txt "$input_pin" '"src/out.mkt", "src/two.mkt"'
refuses 'generator did not write declared output "src/two.mkt"' generate "$p"
[ ! -e "$p/src" ] || fail "some of the outputs were written"
LC_ALL=C sed 's/read/open/' "$fixture" > "$tmp/open.wasm"
p=$tmp/open
package "$p" "$tmp/open.wasm" input.txt "$input_pin" '"src/out.mkt"'
refuses 'cannot instantiate generator: ' generate "$p"

# Links
p=$tmp/links
package "$p" "$fixture" input.txt "$input_pin" '"src/out.mkt"'
mkdir "$tmp/outside"
echo original > "$tmp/outside/out.mkt"
ln -s "$tmp/outside" "$p/src"
refuses 'cannot publish generated sources: ' generate "$p"
rm "$p/src"
mkdir "$p/src"
ln -s "$tmp/outside/out.mkt" "$p/src/out.mkt"
refuses 'cannot publish generated sources: src/out.mkt: expected a regular file' generate "$p"
rm "$p/src/out.mkt"
ln "$tmp/outside/out.mkt" "$p/src/out.mkt"
says 'reproduced 1 generated sources, updated 1' generate "$p"
same "$p/src/out.mkt" "$tmp/source" "the output is not the input"
[ "$(cat "$tmp/outside/out.mkt")" = original ] || fail "another name of an output changed"
rm "$p/input.txt"
ln -s "$tmp/source" "$p/input.txt"
refuses 'cannot read input.txt: expected a regular file' generate "$p"
rm "$p/input.txt"
mkdir "$p/input.txt"
refuses 'cannot read input.txt: expected a regular file' generate "$p"
mv "$p/tools" "$tmp/tools"
ln -s "$tmp/tools" "$p/tools"
rmdir "$p/input.txt"
cp "$tmp/source" "$p/input.txt"
refuses 'cannot read tools/copy.wasm: ' generate "$p"
# The package itself can be named by a link.
package "$tmp/whole" "$fixture" input.txt "$input_pin" '"src/out.mkt"'
ln -s "$tmp/whole" "$tmp/linked"
says 'reproduced 1 generated sources, updated 1' generate "$tmp/linked"
same "$tmp/whole/src/out.mkt" "$tmp/source" "the output is not the input"
refuses "$missing" generate "$tmp/nothing"

# A directory in the place of an output is found before anything changes.
p=$tmp/directory
package "$p" "$fixture" input.txt "$input_pin" '"src/out.mkt"'
mkdir -p "$p/src/out.mkt"
refuses 'cannot publish generated sources: src/out.mkt: expected a regular file' generate "$p"
[ "$(ls -A "$p/src")" = out.mkt ] || fail "files are left in src"

# Sizes of input files. The files have no blocks.
p=$tmp/sizes
package "$p" "$fixture" input.txt "$input_pin" '"src/out.mkt"'
sed 's/^inputs = .*/inputs = ["a", "b"]/' "$p/Kamotsu.toml" > "$tmp/manifest"
cp "$tmp/manifest" "$p/Kamotsu.toml"
sparse() { rm -f "$1"; dd if=/dev/zero of="$1" bs=1 count=0 seek="$2" 2> /dev/null; }
sparse "$p/a" 33554433
sparse "$p/b" 0
refuses 'cannot read a: generator file exceeds 32 MiB' generate "$p" --inputs-digest
sparse "$p/a" 33554432
says '2cf619cabaf834e8148e412c7e2aac248c26a9cc0659137a090be4f2c047e2ce' generate "$p" --inputs-digest
sparse "$p/b" 1
refuses 'generator inputs exceed 32 MiB' generate "$p" --inputs-digest

# An output of any size is replaced when its length is wrong.
sparse "$tmp/whole/src/out.mkt" 33554433
says 'reproduced 1 generated sources, updated 1' generate "$tmp/whole"
same "$tmp/whole/src/out.mkt" "$tmp/source" "a large output was kept"

# Manifests
p=$tmp/manifests
package "$p" "$fixture" input.txt "$input_pin" '"src/out.mkt"'
cp "$p/Kamotsu.toml" "$tmp/manifest"
manifest() { # SED_SCRIPT TEXT
    sed "$1" "$tmp/manifest" > "$p/Kamotsu.toml"
    if cmp -s "$tmp/manifest" "$p/Kamotsu.toml"; then fail "nothing changed: $1"; fi
    refuses "$2" generate "$p"
}
manifest '/^\[generator\]/,$d' 'package has no [generator] declaration'
manifest 's/^makoto = .*/makoto = "9.0.0"/' 'toolchain'
manifest 's/^outputs = .*/outputs = []/' 'a generator must declare at least one output'
manifest 's/^outputs = .*/outputs = ["src\/a\/out.mkt"]/' 'must be a module, spec or proof source under src/'
manifest 's/^outputs = .*/outputs = ["out.mkt"]/' 'must be a module, spec or proof source under src/'
manifest 's/^inputs = .*/inputs = ["..\/input.txt"]/' 'invalid generator path `../input.txt`'
manifest 's/^inputs = .*/inputs = [".hidden"]/' 'invalid generator path `.hidden`'
manifest 's/^inputs = .*/inputs = ["TOOLS\/copy.wasm"]/' 'overlapping generator paths'
manifest 's/^tool_sha256 = .*/tool_sha256 = "00"/' 'expected 64 lowercase hex digits'
manifest 's/^tool = .*/extra = 1/' 'extra'
cp "$tmp/manifest" "$p/Kamotsu.toml"
echo > "$p/Kamotsu.sources.lock"
refuses 'the package has a source lock' generate "$p"

# The other commands
[ "$("$tool" check "$fixture")" = valid ] || fail "the fixture is not valid"
printf '\000asm\002\000\000\000' > "$tmp/two.wasm"
refuses 'not a WebAssembly 1 module' check "$tmp/two.wasm"
mkdir "$tmp/run"
"$tool" run "$fixture" "$tmp/package" "$tmp/run" src/out.mkt input.txt > "$tmp/out"
same "$tmp/run/src/out.mkt" "$tmp/source" "run wrote something else"
grep -qx "fuel 5" "$tmp/out" || fail "unexpected fuel for copy.wasm"
status=0
"$tool" generate 2> /dev/null || status=$?
[ "$status" = 2 ] || fail "missing arguments were accepted"
echo "toolchain/wasm: all checks passed"
