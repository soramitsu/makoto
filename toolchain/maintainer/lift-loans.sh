#!/bin/sh
# Build and test the Makoto source transformer. Example invocation
#   sh toolchain/maintainer/lift-loans.sh target/toolchain/makoto-seed target/lift
#   target/lift/lift-loans < toolchain/tools/records.mkt > target/lift/records.mkt
# Require success before using stdout. The transformer handles guards,
# boolean bindings, assignments and returns, and single casts or remainders
# on mutable calls. Check the generated module in its original package.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 MAKOTO_SEED NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
seed=$(command -v "$1")
out=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
data=$here/maintainer/lift-loans
mkdir -p "$(dirname "$out")"
mkdir "$out"
pkg=$out/transformer
mkdir "$pkg" "$pkg/src"
cp "$data/main.mkt" "$data/rewriter.mkt" "$data/rewriter.spec.mkt" "$pkg/src/"
cp "$data"/Kamotsu.toml "$data"/Kotowari.toml "$pkg/"
for name in tokens lex; do
    cp "$here/src/$name.mkt" "$here/src/$name.spec.mkt" "$pkg/src/"
done
compile() {
    "$seed" < "$1" > "$2.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$2.c" -o "$2"
}
sh "$here/input.sh" "$pkg/src" rewriter tokens lex > "$out/transformer.mkt"
compile "$out/transformer.mkt" "$out/lift-loans"

# A skipped call prints 0. A second evaluation or reordered operand changes
# the trace. Loop tests include the final short-circuited guard.
compile "$data/control.mkt" "$out/original"
"$out/lift-loans" < "$data/control.mkt" > "$out/generated.mkt"
compile "$out/generated.mkt" "$out/generated"
printf '12345678891234567' > "$out/expected"
"$out/original" > "$out/before"
"$out/generated" > "$out/after"
cmp "$out/expected" "$out/before"
cmp "$out/expected" "$out/after"
for statement in 'let __mkc_call_1: bool = true;' 'if a(f(&mut x)) {}' \
    'let ok = !a(f(&mut x));' 'ok = x && a(f(&mut x));'; do
    printf 'fn main() { %s }\n' "$statement" > "$out/rejected.mkt"
    status=0
    "$out/lift-loans" < "$out/rejected.mkt" > "$out/discarded" || status=$?
    [ "$status" = 1 ] || { echo 'Expected a clean refusal' >&2; exit 1; }
done
# An indexed destination may have observable effects. Keep its order.
printf '%s\n' 'fn write() { data[index()] = convert(&mut x) as u64; }' > "$out/place.mkt"
"$out/lift-loans" < "$out/place.mkt" > "$out/kept"
cmp "$out/place.mkt" "$out/kept"
# The verifier includes a module larger than two MiB.
dd if=/dev/zero bs=65536 count=64 2>/dev/null | tr '\000' ' ' > "$out/full"
"$out/lift-loans" < "$out/full" > "$out/kept"
cmp "$out/full" "$out/kept"
printf ' ' >> "$out/full"
status=0
"$out/lift-loans" < "$out/full" > "$out/rejected-size" || status=$?
[ "$status" = 2 ] && [ ! -s "$out/rejected-size" ] || exit 1
echo "Passed short-circuit, size and rejection controls for $out/lift-loans"
if [ -n "${KAMOTSU:-}" ]; then
    # The original fixture exercises the E0655 diagnostic. Keep both
    # packages for inspection and check every generated safety obligation.
    for case_name in before-check after-check; do
        mkdir "$out/$case_name" "$out/$case_name/src"
        cp "$pkg"/*.toml "$out/$case_name/"
    done
    cp "$data/control.mkt" "$out/before-check/src/main.mkt"
    cp "$out/generated.mkt" "$out/after-check/src/main.mkt"
    if "$KAMOTSU" --package "$out/before-check" check > "$out/before.log" 2>&1; then
        echo 'Expected the original mutable call positions to be refused.' >&2
        exit 1
    fi
    grep -F 'error[E0655]' "$out/before.log" > /dev/null
    "$KAMOTSU" --package "$out/after-check" check
    "$KAMOTSU" --package "$pkg" proof-coverage --report "$out/coverage.json"
    "$KAMOTSU" --package "$pkg" test --native
fi
