#!/bin/sh
# Build the program that makes and replays the Lean evidence about the linked
# Norito program, and print its path.
#   build.sh             use the program built from these sources before, if any
#   build.sh --sources   list the files that this program was built from
# It is kept below target/ of this checkout, where it finds formal/saniwa.
# MAKOTO_LINKED_PROOFS names a program that is already built.
# MAKOTO_TOOLS holds the compiler makoto-seed.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
[ "$#" = 0 ] || { [ "$#" = 1 ] && [ "$1" = --sources ]; } || { echo 'usage: build.sh [--sources]' >&2; exit 2; }
if [ "$#" = 0 ] && [ -n "${MAKOTO_LINKED_PROOFS:-}" ]; then
    test -f "$MAKOTO_LINKED_PROOFS" && test -x "$MAKOTO_LINKED_PROOFS" || exit 2
    printf '%s\n' "$MAKOTO_LINKED_PROOFS"
    exit
fi
standard='bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode
    git_tree file_snapshot file_buffer binary64 json byte_writer float_shortest'
part() {
    prefix=$1
    shift
    for name do printf 'toolchain/%s%s\n' "$prefix" "$name"; done
}
modules=$(
    part base/ diag
    part certify/cert_ number json text names value toml digest semver codes schema report manifest files sources policy lock
    part sources/src_ toml object
    part cgen/cg_ text files
    part recipe/rc_ target archive base
    part lean/ln_ evidence process measure toolchain verdict base driver
    echo formal/native/saniwa/linked_proofs/claims
)
sources() (
    cd "$root"
    for path in $modules formal/native/saniwa/linked_proofs/main; do
        for ext in mkt spec.mkt proof.mkt; do
            if [ -f "$path.$ext" ]; then echo "$path.$ext"; fi
        done
    done
    printf '%s\n' formal/native/saniwa/linked_proofs/build.sh toolchain/build-tool.sh toolchain/input.sh \
        toolchain/recipe/archive.sh toolchain/host/bind.sh toolchain/host/host.h toolchain/host/host.mkt \
        toolchain/host/host_calls.mkt
)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/linked-proofs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
compiler=${MAKOTO_TOOLS:-$root/target/toolchain}/makoto-seed
test -x "$compiler" || { echo "missing Makoto compiler $compiler" >&2; exit 1; }
if command -v sha256sum >/dev/null 2>&1; then sum() { sha256sum "$@"; }; else sum() { shasum -a 256 "$@"; }; fi
{ sum <"$compiler"; "${CC:-cc}" --version; echo "${OPTIMIZE:--O2}"; } >"$tmp/settings"
# Each program has the digests of its inputs beside it.
found=''
for inputs in "$root"/target/linked-proofs/*/inputs; do
    place=${inputs%/inputs}
    if [ -x "$place/linked-proofs" ] && cmp -s "$tmp/settings" "$place/settings" &&
        (cd "$root" && sum -c "$inputs" >/dev/null 2>&1); then
        found=$place
        break
    fi
done
if [ -z "$found" ]; then
    sources >"$tmp/sources"
    # The inputs are these sources and every file that the program carries.
    MAKOTO_INVENTORY="$tmp/inputs" sh "$root/toolchain/recipe/archive.sh" "$tmp/carried" $(cat "$tmp/sources")
    test -s "$tmp/inputs"
    key=$(cat "$tmp/inputs" "$tmp/settings" | sum | cut -d' ' -f1)
    found=$root/target/linked-proofs/$key
    sh "$root/toolchain/build-tool.sh" "$compiler" "$here/main.mkt" "$tmp/program" \
        --std "$standard" --embed "$tmp/carried" -- $(for path in $modules; do echo "$root/$path"; done) >&2
    # An edit during the build would give the program the wrong inventory.
    (cd "$root" && sum -c "$tmp/inputs" >/dev/null 2>&1) || { echo 'the sources changed during the build' >&2; exit 1; }
    mkdir -p "$found"
    # Another build of the same inputs writes the same files. Each has its
    # own new names, and the program comes last.
    for part in settings inputs program; do
        cp "$tmp/$part" "$found/$part.$$"
        name=$part
        if [ "$part" = program ]; then name=linked-proofs; fi
        mv -f "$found/$part.$$" "$found/$name"
    done
fi
if [ "$#" = 1 ]; then cut -c67- "$found/inputs"; else printf '%s\n' "$found/linked-proofs"; fi
