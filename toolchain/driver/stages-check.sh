#!/bin/sh
# Check that kamotsu uses no file of its installation that is missing or
# that another build made.
#   stages-check.sh INSTALLATION      (the directory with bin and libexec)
# Each case changes one file in a copy. The command that would use it must
# end with status 3 and K0101, name the file and write nothing. A command
# that does not use it must work as before.
set -eu
from=$(CDPATH='' cd "$1" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/kamotsu-stages.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export HOME="$tmp/home" XDG_CACHE_HOME="$tmp/home/cache" KAMOTSU_EVIDENCE_CACHE=off LC_ALL=C
fail() { echo "stages-check.sh: $*" >&2; exit 1; }

mkdir -p "$tmp/home" "$tmp/at/bin" "$tmp/at/libexec/makoto" "$tmp/p/src"
cp "$from"/bin/* "$tmp/at/bin/"
cp "$from"/libexec/makoto/* "$tmp/at/libexec/makoto/"
stages=$tmp/at/libexec/makoto
cat > "$tmp/p/Kamotsu.toml" <<'TOML'
[package]
name = "p"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[capabilities]
io = true
TOML
cat > "$tmp/p/src/main.mkt" <<'MKT'
mod api;

#[test]
fn small() {
    let a = api::half(8);
    assert a <= 8;
}

fn main() uses io {
    if api::half(6) <= 6 { println(); }
}
MKT
# A Metal map needs a public function, and that needs a specification.
echo 'pub fn half(a: u32) -> u32 { a / 2 }' > "$tmp/p/src/api.mkt"
echo 'pub fn half(a: u32) -> u32 ensures result <= a; example half(8) admits 4; example half(8) forbids 9;' > "$tmp/p/src/api.spec.mkt"

# Two versions of a library. The new promise needs a proof.
for version in 1 2; do
    mkdir -p "$tmp/v$version/src"
    cat > "$tmp/v$version/Kamotsu.toml" <<TOML
[package]
name = "sample"
version = "1.0.$version"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["api"]
TOML
    echo 'pub fn small(a: u8) -> u8 { a % 10 }' > "$tmp/v$version/src/api.mkt"
done
echo 'pub fn small(a: u8) -> u8 ensures result <= 9; example small(15) admits 5; example small(15) forbids 10;' > "$tmp/v1/src/api.spec.mkt"
echo 'pub fn small(a: u8) -> u8 ensures result < 10; example small(15) admits 5; example small(15) forbids 10;' > "$tmp/v2/src/api.spec.mkt"

# Every file below the package, as a list that a command must not change. Only
# the history of builds and its lock are left out, because `build` records
# every attempt.
files() { (cd "$tmp/p" && find . -type f | grep -vx './target/kamotsu/build-history\(-v1\.json\|\.lock\)' | LC_ALL=C sort); }
run() { # STATUS WORDS ...
    want=$1
    shift
    code=0
    case $1 in
        emit-metal) shift; "$tmp/at/bin/makotoc" emit-metal "$tmp/p" "$@" > "$tmp/out" 2> "$tmp/err" || code=$? ;;
        *) "$tmp/at/bin/kamotsu" --package "$tmp/p" "$@" > "$tmp/out" 2> "$tmp/err" || code=$? ;;
    esac
    [ "$code" = "$want" ] || { cat "$tmp/out" "$tmp/err" >&2; fail "status $code, not $want: $*"; }
}
good() { run 0 "$@"; rm -rf "$tmp/p/target"; }
refused() { # FILE REASON WORDS ...
    name=$1 reason=$2
    shift 2
    before=$(files)
    run 3 "$@"
    grep -q 'K0101' "$tmp/err" || fail "no K0101: $*"
    grep -qF "$name" "$tmp/err" || fail "$name is not named: $*"
    grep -qF "$reason" "$tmp/err" || fail "another reason: $*"
    [ ! -s "$tmp/out" ] || fail "output of a refused command: $*"
    [ "$before" = "$(files)" ] || fail "files of a refused command: $*"
}

# The command that uses FILE, and one that does not.
damaged() { # FILE OTHER WORDS ...
    file=$1 other=$2
    shift 2
    good "$@"
    mv "$stages/$file" "$tmp/kept"
    # Every command asks for a complete installation.
    refused "$file" 'is missing' "$@"
    refused "$file" 'is missing' $other
    mkdir "$stages/$file"
    refused "$file" 'is missing' "$@"
    rmdir "$stages/$file"
    # One byte more. The same length with a changed byte.
    cp "$tmp/kept" "$stages/$file"
    printf 'x' >> "$stages/$file"
    refused "$file" 'does not belong to this build' "$@"
    good $other
    cp "$tmp/kept" "$stages/$file"
    printf 'x' | dd of="$stages/$file" bs=1 seek=100 conv=notrunc 2> /dev/null
    if cmp -s "$tmp/kept" "$stages/$file"; then fail "$file did not change"; fi
    refused "$file" 'does not belong to this build' "$@"
    # Another program of the same build in its place.
    if [ "$file" != makoto-lint ]; then cp "$stages/makoto-lint" "$stages/$file"; else cp "$stages/core-run" "$stages/$file"; fi
    refused "$file" 'does not belong to this build' "$@"
    rm "$stages/$file"
    mv "$tmp/kept" "$stages/$file"
    good "$@"
    echo "$file: refused when missing, a directory, longer, changed or another program"
}
run 0 --version
damaged kernel.core.json lint check
damaged proof-stage lint check
damaged core-emit-c check build
damaged core-run check run
damaged core-tests check test --native
damaged makoto-lint check lint
damaged core-emit-metal check emit-metal --release --item api::half --device-function
damaged compat-stage check compat --from "$tmp/v1" --to "$tmp/v2" --cert-dir "$tmp/p/target/certificates"
damaged learn-minimize check learn --minimize --item api::half --bounds '[[2,9]]'
