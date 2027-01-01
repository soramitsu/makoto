#!/bin/sh
# build.sh [--grouped] MAKOTO_SEED|--snapshot NEW_EXECUTABLE [NEW_TEST_EXECUTABLE]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
entry=main
modules=poisson
if [ "${1:-}" = --grouped ]; then
    entry=grouped
    modules='factors select scan monitor'
    shift
fi
seed=${1:?expected a Makoto compiler}
out=${2:?expected a new executable path}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-poisson.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$seed" = --snapshot ]; then
    # Compile the same pinned starter as toolchain/bootstrap.sh in isolation.
    gzip -dc "$here/../../seed.c.gz" > "$tmp/seed.c"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$tmp/seed.c")
    else
        hash=$(shasum -a 256 < "$tmp/seed.c")
    fi
    if [ "${hash%% *}" != "$(cat "$here/../../seed.sha256")" ]; then
        echo "Makoto snapshot digest mismatch" >&2
        exit 1
    fi
    seed=$tmp/seed
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/seed.c" -o "$seed"
fi
cp "$here/$entry.mkt" "$tmp/main.mkt"
cp "$here/../real.mkt" "$tmp/"
for name in $modules; do cp "$here/$name.mkt" "$tmp/"; done
sh "$here/../../maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    binary64 float_parse bytes decimal json hex little_endian byte_writer float_shortest \
    -- real $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/main.c"
compile_poisson() {
    if [ -e "$1" ] || [ -L "$1" ]; then
        echo "refusing to replace $1" >&2
        exit 1
    fi
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types \
        -fwrapv -fno-strict-aliasing "$tmp/main.c" -o "$@"
}
compile_poisson "$out"
if [ "$#" -eq 3 ]; then compile_poisson "$3" -DMAKOTO_TEST; fi
