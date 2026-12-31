#!/bin/sh
# Fit and validate one model in a private, locked copy of a local library.
# No proof or release artifact is issued.
set -eu
architecture=$1
shift
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tools=${MAKOTO_TOOLS:-$here/../../../../target/toolchain}
case $architecture in
    memory)
        checked=${MAKOTO_MEMORY_CHECKED:-$tools/makoto-checked}
        parts=${MEMORY_PARTS:-}
        command=memory ;;
    bit-tree)
        checked=${MAKOTO_BIT_TREE_CHECKED:-$tools/makoto-checked}
        parts=${BIT_TREE_PARTS:-}
        command=bit_tree ;;
    discover)
        checked=${MAKOTO_DISCOVER_CHECKED:-$tools/makoto-checked}
        parts=${DISCOVER_PARTS:-}
        command=discover ;;
    representation)
        checked=${MAKOTO_REPRESENTATION_CHECKED:-$tools/makoto-checked}
        parts=${REPRESENTATION_PARTS:-}
        command=representation ;;
    *) exit 2 ;;
esac
usage() {
    echo "usage: $command/learn.sh PACKAGE --item MODULE::TEACHER --as MODULE::TARGET --samples N --max-error 0 [--measure-core] --out NEW_DIR" >&2
    exit 2
}
fail() { echo "$architecture: $1" >&2; exit 1; }
[ "$#" -gt 0 ] || usage
package=$1
shift
teacher='' target='' samples='' error='' out='' measure=0
while [ "$#" -gt 0 ]; do
    if [ "$1" = --measure-core ]; then
        [ "$measure" = 0 ] || usage
        measure=1
        shift
        continue
    fi
    [ "$#" -ge 2 ] && [ -n "$2" ] || usage
    case $1 in
        --item) [ -z "$teacher" ] || usage; teacher=$2 ;;
        --as) [ -z "$target" ] || usage; target=$2 ;;
        --samples) [ -z "$samples" ] || usage; samples=$2 ;;
        --max-error) [ -z "$error" ] || usage; error=$2 ;;
        --out) [ -z "$out" ] || usage; out=$2 ;;
        *) usage ;;
    esac
    shift 2
done
[ "$error" = 0 ] && [ -n "$out" ] || usage
case $samples in ''|0*|*[!0-9]*|??????*) usage ;; esac
[ "$samples" -ge 2 ] && [ "$samples" -le 65536 ] || usage
for name in "$teacher" "$target"; do
    case $name in *[!A-Za-z0-9_:]*) usage ;; esac
    printf '%s\n' "$name" | LC_ALL=C grep -Eqx '[A-Za-z_][A-Za-z0-9_]*::[A-Za-z_][A-Za-z0-9_]*' || usage
done
owner=${teacher%%::*}
[ "${target%%::*}" = "$owner" ] && [ "$teacher" != "$target" ] || usage
case $package in -*) package=./$package ;; esac
case $out in -*) out=./$out ;; */) usage ;; esac
parent=$(dirname "$out")
[ -d "$parent" ] || fail "missing parent directory $parent"
available() { [ ! -e "$out" ] && [ ! -L "$out" ] || fail "refusing to replace $out"; }
available
file=src/$owner.mkt
[ -f "$package/Kamotsu.toml" ] && [ -d "$package/src" ] && [ -f "$package/$file" ] ||
    fail "expected a local package with $file"
[ ! -L "$package/Kamotsu.toml" ] && [ ! -L "$package/src" ] || fail 'expected regular package sources'
unusual=$(find "$package/src" ! -type f ! -type d -print)
[ -z "$unusual" ] || fail 'refusing links or special files in package sources'
[ ! -e "$package/Kamotsu.sources.lock" ] && [ ! -L "$package/Kamotsu.sources.lock" ] ||
    fail 'a copied library cannot preserve pinned sources'
if [ -e "$package/Kotowari.toml" ] || [ -L "$package/Kotowari.toml" ]; then
    [ -f "$package/Kotowari.toml" ] && [ ! -L "$package/Kotowari.toml" ] ||
        fail 'expected a regular package policy'
fi
if [ -e "$package/proofs" ] || [ -L "$package/proofs" ]; then
    [ -d "$package/proofs" ] && [ ! -L "$package/proofs" ] || fail 'expected a regular proofs directory'
    unusual=$(find "$package/proofs" ! -type f ! -type d -print)
    [ -z "$unusual" ] || fail 'refusing links or special files in proofs'
fi

resolver=$tools/makoto-package
[ -x "$checked" ] && [ -x "$resolver" ] || fail 'build the self-hosted tools or set MAKOTO_TOOLS'
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-$architecture-learn.XXXXXXXX")
stage=''
cleanup() {
    rm -rf "$tmp"
    if [ -n "$stage" ]; then rm -rf "$stage"; fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/source"
cp "$package/Kamotsu.toml" "$tmp/source/"
cp -R "$package/src" "$tmp/source/src"
# Retain review inputs. A proof lock belongs to the previous implementation.
[ ! -f "$package/Kotowari.toml" ] || cp "$package/Kotowari.toml" "$tmp/source/"
[ ! -d "$package/proofs" ] || cp -R "$package/proofs" "$tmp/source/proofs"
[ ! -e "$tmp/source/src/main.mkt" ] || fail 'expected a library without src/main.mkt'
if [ -z "$parts" ]; then
    parts=$tmp/parts
    sh "$here/build.sh" "$tools/makoto-seed" "$parts" "$architecture"
fi
[ "$(cat "$parts/architecture")" = "$architecture" ] || fail "wrong learner in $parts"
"$parts/link" manifest < "$tmp/source/Kamotsu.toml" || fail 'expected a standalone library without dependencies'
compile() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O0 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@"
}
link() {
    "$parts/link" "$1" "$owner" "${teacher#*::}" "${target#*::}" "$2"
}
run_panel() {
    "$resolver" lock "$3" > "$tmp/$2.lock"
    "$resolver" locked "$1" "$tmp/$2.lock" > "$tmp/$2.source"
    "$checked" < "$tmp/$2.source" > "$tmp/$2.package.c"
    link join "$parts/runner" < "$tmp/$2.source" > "$tmp/$2.in"
    "$checked" < "$tmp/$2.in" > "$tmp/$2.c"
    compile "$tmp/$2.c" -o "$tmp/$2"
    mkdir "$tmp/$2.run"
    (cd "$tmp/$2.run" && "../$2" "$2" "$samples") </dev/null > "$tmp/$2.report"
}
run_panel "$tmp/source" train "$package"
[ "$(wc -l < "$tmp/train.report")" -eq 2 ] || fail 'incomplete training report'
if [ "$measure" = 1 ]; then
    # Derive the identity from exactly the bytes accepted by the checked
    # compiler. Require the same executable closure after replacement.
    sh "$here/../../identity/lower/build.sh" "$tools/makoto-seed" "$tmp/reader"
    "$tmp/reader" "$owner" "${teacher#*::}" < "$tmp/train.source" > "$tmp/teacher"
fi
sed -n '2p' "$tmp/train.report" | tr -d '\n' > "$tmp/body"
stage=$(mktemp -d "$parent/.makoto-$architecture.XXXXXXXX")
cp -R "$tmp/source/." "$stage/"
link replace "$tmp/body" < "$tmp/source/$file" > "$stage/$file"
run_panel "$stage" validate "$stage"
[ "$(wc -l < "$tmp/validate.report")" -eq 3 ] || fail 'incomplete validation report'
head -n 2 "$tmp/validate.report" > "$tmp/refit"
cmp "$tmp/train.report" "$tmp/refit" || fail 'candidate changed the fitted model or the generated body'
if [ "$measure" = 1 ]; then
    "$tmp/reader" "$owner" "${teacher#*::}" < "$tmp/validate.source" > "$tmp/again"
    cmp "$tmp/teacher" "$tmp/again" || fail 'teacher changed after emission'
    "$tmp/reader" "$owner" "${target#*::}" < "$tmp/validate.source" > "$tmp/candidate"
    sed -n '3p' "$tmp/validate.report" > "$tmp/panels"
    sh "$here/../../identity/build.sh" "$tools/makoto-seed" "$tmp/identity"
    "$tmp/identity" account "$tmp/teacher" "$tmp/candidate" "$tmp/panels" > "$tmp/fields"
fi

# Run the package's own tests and examples independently of the learner.
compile -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/validate.package.c" -o "$tmp/tests"
mkdir "$tmp/tests.run"
(cd "$tmp/tests.run" && ../tests) </dev/null >&2
"$resolver" locked "$stage" "$tmp/validate.lock" > "$tmp/final"
cmp "$tmp/final" "$tmp/validate.source"
cmp "$tmp/source/Kamotsu.toml" "$stage/Kamotsu.toml"
for entry in Kotowari.toml proofs; do
    if [ -e "$tmp/source/$entry" ]; then
        diff -r "$tmp/source/$entry" "$stage/$entry" || fail "changed package input $entry"
    else
        [ ! -e "$stage/$entry" ] && [ ! -L "$stage/$entry" ] || fail "unexpected package input $entry"
    fi
done
{
    printf '{"schema":"makoto-%s/1","item":"%s","as":"%s","selection":"static","model":' "$architecture" "$teacher" "$target"
    sed -n '1p' "$tmp/validate.report" | tr -d '\n'
    if [ "$measure" = 1 ]; then
        printf ','
        cat "$tmp/fields"
    else
        printf ',"validation":'
        sed -n '3p' "$tmp/validate.report" | tr -d '\n'
    fi
    printf '}\n'
} > "$stage/learn.json"
available
# Claim the directory exclusively. Move the manifest last so an
# interrupted publication cannot be resolved as a complete package.
mkdir -m 700 "$out" || fail "refusing to replace $out"
mv "$stage/src" "$stage/learn.json" "$out/"
for entry in Kotowari.toml proofs; do
    [ ! -e "$stage/$entry" ] || mv "$stage/$entry" "$out/"
done
mv "$stage/Kamotsu.toml" "$out/"
rmdir "$stage"
stage=''
echo "Learned $target from $samples initial rows. Checked 4096 random and 512 boundary rows."
