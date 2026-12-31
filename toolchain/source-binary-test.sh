#!/bin/sh
# Optional second and third arguments supply a full 0.2 package and its
# immutable inventory pin. The ordinary bootstrap also runs a small check.
set -eu
export LC_ALL=C
derive=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
run_check() {
    expected=$1
    shift
    code=0
    "$derive" source-binary-v1 "$@" >"$tmp/out" 2>"$tmp/diagnostic" || code=$?
    if [ "$code" != "$expected" ]; then
        cat "$tmp/out" "$tmp/diagnostic" >&2
        echo "Unexpected binary source status $code for $*" >&2
        exit 1
    fi
    if [ "$code" != 0 ]; then test ! -s "$tmp/out"; fi
    code=0
    "$derive" source-binary-input-v1 "$@" >"$tmp/verified" 2>"$tmp/input-error" || code=$?
    if [ "$code" != "$expected" ]; then
        cat "$tmp/input-error" >&2
        echo "Unexpected verified input status $code for $*" >&2
        exit 1
    fi
    if [ "$code" != 0 ]; then test ! -s "$tmp/verified"; fi
    for subcommand in source-binary-build-v1 source-binary-build-checked-v1; do
        code=0
        "$derive" "$subcommand" "$@" >"$tmp/$subcommand.c" 2>"$tmp/compile-error" || code=$?
        if [ "$code" != "$expected" ]; then
            cat "$tmp/compile-error" >&2
            echo "Unexpected $subcommand status $code for $*" >&2
            exit 1
        fi
        if [ "$code" != 0 ]; then test ! -s "$tmp/$subcommand.c"; fi
    done
}

candidate() {
    expected=$1
    shift
    code=0
    "$derive" source-binary-candidate-v1 "$@" >"$tmp/candidate" 2>"$tmp/diagnostic" || code=$?
    if [ "$code" != "$expected" ]; then
        cat "$tmp/candidate" "$tmp/diagnostic" >&2
        echo "Unexpected candidate status $code for $*" >&2
        exit 1
    fi
    if [ "$code" != 0 ]; then test ! -s "$tmp/candidate"; fi
}

pkg=$tmp/small
mkdir -p "$pkg/src"
cat >"$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "small"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
MANIFEST
printf 'mod numbers;\nfn main() {}\n' >"$pkg/src/main.mkt"
echo 'pub fn identity(x: usize) -> usize ensures result == x;' >"$pkg/src/numbers.spec.mkt"
echo 'pub fn identity(x: usize) -> usize { x }' >"$pkg/src/numbers.mkt"

header='makoto-source-binary/1 makoto-qualified-statements/2'
source=57ce21b4ac30cc81869aee50dd4d566ef5c59b225718cd79c547f13d36e6e73b
stream=9c37fe68f11291376e242ced9df6309eac4bea8c24dd0c2bddf546d8ea58d54a
archive=f5d13770d64420666641c3365e1fbf7ce82dfdaf78074e2062bb384d7272f2d7
echo "$header sha256:$source sha256:$stream sha256:$archive 1" >"$tmp/good"
candidate 2
candidate 2 "$pkg" "$tmp/good"
candidate 0 "$pkg"
cmp "$tmp/candidate" "$tmp/good"
run_check 0 "$pkg" "$tmp/good"
grep -Fxq '1 binary source obligations verified.' "$tmp/out"
{
    cat "$pkg/src/main.mkt"
    printf '\n#file numbers\n'
    cat "$pkg/src/numbers.mkt"
    printf '\n#spec numbers\n'
    cat "$pkg/src/numbers.spec.mkt"
} > "$tmp/expected"
cmp "$tmp/expected" "$tmp/verified"
# The proved implementation has a postcondition. The second translation
# checks it at runtime. Both compiler modes must emit valid C.
for mode in source-binary-build-v1 source-binary-build-checked-v1; do
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/$mode.c" -o "$tmp/identity"
    "$tmp/identity"
done
if cmp -s "$tmp/source-binary-build-v1.c" "$tmp/source-binary-build-checked-v1.c"; then
    echo "The checked compiler omitted the identity postcondition." >&2
    exit 1
fi
run_check 2 "$pkg"
run_check 2 "$pkg" "$tmp/good" extra
for change in "s/$source/$stream/" "s/$stream/$archive/" "s/$archive/$source/" \
    's@binary/1@binary/01@' 's@statements/2@statements/1@' 's@statements/2@statements/02@' \
    's/ 1$/ 2/' 's/ 1$/ 0/' 's/ 1$/ 01/' 's/ 1$/ 1 extra/' 's/ 1$/ 18446744073709551616/'; do
    sed "$change" "$tmp/good" >"$tmp/bad"
    run_check 1 "$pkg" "$tmp/bad"
done
printf '\n' >>"$tmp/good"
run_check 1 "$pkg" "$tmp/good"
echo "$header sha256:$source sha256:$stream sha256:$archive 1" >"$tmp/good"

# Changing only the manifest produces the very same input bytes.
# A matching revised source log still cannot enable 0.1 mode here.
sed 's/makoto = "0.2.0"/makoto = "0.1.0"/' "$pkg/Kamotsu.toml" >"$tmp/old"
mv "$pkg/Kamotsu.toml" "$tmp/new"
cp "$tmp/old" "$pkg/Kamotsu.toml"
candidate 1 "$pkg"
run_check 1 "$pkg" "$tmp/good"
old=6667448c4e1eb75ae7be049d2612d4313cf8f5931bca8ea6eb86ad3d0d8128b4
echo "$header sha256:$old sha256:$stream sha256:$archive 1" >"$tmp/bad"
run_check 1 "$pkg" "$tmp/bad"
cp "$tmp/new" "$pkg/Kamotsu.toml"

# Independently pin the actual false implementation and its full
# statement bytes. Refusal must come from the proof checker.
echo 'pub fn identity(x: usize) -> usize { 0 }' >"$pkg/src/numbers.mkt"
run_check 1 "$pkg" "$tmp/good"
wrong=fa9780dc94206b0c0459cfb467a29a378f624778c071563c455efc97cade6fac
changed=e39686107a80efecac26374d8784bd8574075f9a4036320f842ef918eaede2c1
false_claim=1e00e7adc6857d83d554ad047358dd4e3523a82f78ace67aff3d1236b9268da1
echo "$header sha256:$wrong sha256:$changed sha256:$false_claim 1" >"$tmp/bad"
candidate 3 "$pkg"
grep -Fxq 'Cannot establish numbers::identity#s0.postcondition.1' "$tmp/diagnostic"
run_check 3 "$pkg" "$tmp/bad"
grep -Fxq 'Cannot establish numbers::identity#s0.postcondition.1' "$tmp/diagnostic"
echo 'Verified binary package controls and refusal of a pinned false claim.'

if [ "$#" = 3 ]; then
    run_check 0 "$2" "$3"
    cat "$tmp/out"
elif [ "$#" != 1 ]; then
    exit 2
fi
