#!/bin/sh
# Invoked by check.sh after the pinned Makoto verifier and proof producer
# have been built. The independent replay branch needs no Lean libraries
# from Mathlib or NYLL. Both branches start the backend in an empty kernel.
set -eu
mode=${1:?expected foundations or rebuild}
tmp=${2:?expected a private staging directory}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
base=${MAKOTO_FOUNDATIONS_DIR:-$here/../../target/reciprocity}
case "$mode" in test|foundations|rebuild) ;; *) exit 2 ;; esac
if [ "$mode" != test ]; then
    if [ ! -x "$base/lean/bin/leanchecker" ]; then
        echo 'Missing pinned backend. Run sh examples/learn-reciprocity/prepare.sh and check.sh rebuild.' >&2
        exit 1
    fi
    base=$(CDPATH='' cd "$base" && pwd -P)
fi
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
sys=$base/lean
lib=$base/cft/.lake
archive=$base/exports
pins=$here/foundations.sha256
export LC_ALL=C
cd "$tmp"
pin() {
    expected=$(awk -v name="$1" '$2 == name {print $1}' "$pins")
    test "${#expected}" = 64
    if command -v sha256sum >/dev/null 2>&1; then
        value=$(sha256sum < "$1")
    else
        value=$(shasum -a 256 < "$1")
    fi
    if [ "${value%% *}" != "$expected" ]; then
        echo "Unexpected bytes in $1" >&2
        exit 1
    fi
}
backend() {
    env -i PATH="$sys/bin:/usr/bin:/bin" LEAN_SYSROOT="$sys" LEAN_PATH="$modules" "$@"
}
check_export() {
    pin "$1.ndjson"
    ./closure "$1" "$1.ndjson"
    ./statement "$1.ndjson" > "$1.type"
    diff -u "$here/$1.type" "$1.type"
    echo "$1 exported theorem type reconstructed and matched"
    backend leanchecker --from-export "$1.ndjson" > "$1.verdict" || { cat "$1.verdict" >&2; exit 1; }
    grep -Fxq 'Lean default kernel accepts the solution' "$1.verdict"
    echo "$1 proof dependencies replayed from the empty Lean kernel"
}
modules=
./artin > Unramified.lean
pin Unramified.lean
if [ "$mode" = test ]; then
    echo 'Artin proof source reproduced. Use foundations for kernel replay.'
    exit 0
fi
backend lean --version | grep -q 'version 4\.36\.0, .*commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9,'
if [ "$mode" = rebuild ]; then
    if [ ! -d "$lib/build/lib/lean/Nyll" ]; then
        echo 'Run sh examples/learn-reciprocity/prepare.sh before rebuilding.' >&2
        exit 1
    fi
    modules=$tmp
    for dep in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
        modules=$modules:$lib/packages/$dep/.lake/build/lib/lean
    done
    modules=$modules:$lib/build/lib/lean:$sys/lib/lean
    backend lean -o Unramified.olean Unramified.lean
    backend leanexport Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries -- \
        propext Classical.choice Quot.sound PowerSeries.WithPiTopology.hasProd_one_sub_X_pow > euler.ndjson
    backend leanexport Unramified -- propext Classical.choice Quot.sound Makoto.unramifiedArtinNorm > norm.ndjson
    # The negative control makes the prime class map to the identity.
    sed 's/arithFrobAt (𝓞 K) (L ≃ₐ\[K\] L) w.asIdeal := by/1 := by/' Unramified.lean > False.lean
    if cmp -s Unramified.lean False.lean; then echo 'Ineffective statement mutation' >&2; exit 1; fi
    if backend lean False.lean > invalid.log 2>&1; then exit 1; fi
    grep -iq 'type mismatch' invalid.log
    modules=
else
    for file in euler.ndjson norm.ndjson; do
        if [ ! -f "$archive/$file" ]; then
            echo 'Missing export. Run sh examples/learn-reciprocity/check.sh rebuild.' >&2
            exit 1
        fi
        # Freeze both inputs before hashing, the axiom audit and kernel replay.
        cp "$archive/$file" "$file"
    done
fi
check_export euler
check_export norm
if [ "$mode" = rebuild ]; then
    sh "$here/closure-test.sh" "$tmp" "$sys"
    mkdir -p "$archive"
    for file in euler.ndjson norm.ndjson; do
        if [ -e "$archive/$file" ]; then
            cmp "$archive/$file" "$file"
        else
            mv "$file" "$archive/$file"
        fi
    done
fi
