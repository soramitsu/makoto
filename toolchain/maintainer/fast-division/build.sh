#!/bin/sh
# Build an opt-in development compiler without changing the checkout.
set -eu
seed=${1:?expected seed path or --snapshot}
out=${2:?expected a new work directory}
mode=${3:-compile}
case $mode in sources|quick|compile|check) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
mkdir -m 700 "$out"
cp -R "$host/src" "$host/runtime" "$out/"
frame() {
    sh "$host/input.sh" "$out/src" compiler statements expr storage scan modules symbols tokens number emit lex
}
sha256() {
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$1")
    else
        digest=$(shasum -a 256 < "$1")
    fi
    printf '%s\n' "${digest%% *}"
}
build() {
    "$seed" < "$out/$1.input" > "$out/$1.c"
    "${CC:-cc}" -std=c11 "$2" -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$out/$1.c" -o "$out/$1"
}

frame > "$out/input"
if ! grep -Fxq "input $(sha256 "$out/input")" "$host/seed.qualification"; then
    echo 'Fast division requires the pinned compiler sources.' >&2
    exit 1
fi
if [ "$seed" = --snapshot ]; then
    gzip -dc "$host/seed.c.gz" > "$out/seed.c"
    if [ "$(sha256 "$out/seed.c")" != "$(cat "$host/seed.sha256")" ]; then
        echo 'Bootstrap snapshot digest mismatch.' >&2
        exit 1
    fi
    seed=$out/seed
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$out/seed.c" -o "$seed"
fi

# The original runtime must reproduce the qualified embedding exactly.
cp "$out/runtime/source.mkt" "$out/render.input"
build render -O1
mv "$out/runtime/magnitude.mkt" "$out/original.mkt"
"$out/render" < "$out/original.mkt" > "$out/original.line"
grep '^        if !magnitude_runtime(b"// Magnitudes' "$out/src/compiler.mkt" > "$out/embedded.line"
cmp "$out/original.line" "$out/embedded.line"
{
    sed '/^fn zmag_div(/,$d' "$out/original.mkt"
    cat "$here/division.mkt"
    sed -n '/^\/\/ Generate one extra limb/,$p' "$out/original.mkt"
} > "$out/runtime/magnitude.mkt"
"$out/render" < "$out/runtime/magnitude.mkt" > "$out/candidate.line"
(
    cd "$out"
    mv src/compiler.mkt original.compiler
    sed '/^        if !magnitude_runtime(b"\/\/ Magnitudes/{
r candidate.line
d
}' original.compiler > src/compiler.mkt
)
frame > "$out/compiler.input"
if [ "$(sha256 "$out/compiler.input")" != 8d585dcb921a11ebac98dbf98334f37c81bbf37510179e5d0053242c8e00ad6f ]; then
    echo 'Unexpected development compiler source after embedding division.' >&2
    exit 1
fi
case $mode in
    sources) exit 0 ;;
    quick) exec sh "$here/test.sh" "$seed" "$out" quick ;;
esac
build compiler -O1
if [ "$mode" = check ]; then
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$out/compiler.input" > "$out/checked.input"
    build checked -O0
    sh "$here/test.sh" "$seed" "$out" check
fi
