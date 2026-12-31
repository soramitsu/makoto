#!/bin/sh
# Build a relocatable distribution for this host from this source tree.
#   package.sh [--output DIRECTORY] [--source] [--jobs N] [--stages DIRECTORY]
# DIRECTORY (default target/packages) gets makoto-TARGET.tar.gz with
#   bin/kamotsu, bin/makotoc      the commands
#   libexec/makoto/*              the programs that kamotsu starts
#   share/makoto/formal/saniwa/*  the verifier of the Lean profile
#   LICENSE
# and its SHA-256 in makoto-TARGET.tar.gz.sha256. With --source it also gets
# makoto-compiler-source.tar.gz, which holds every file that this build read.
# This script builds the same archives from it.
# The only tools are a C11 compiler ($CC, default cc) and POSIX utilities. The
# compiler comes from toolchain/seed.c.gz. Two builds of one source with the
# same tools give the same bytes. On Linux CC has to link static programs for
# musl, for example CC=musl-gcc.
# --stages takes finished programs, and the file inventory, from a directory
# with the layout of driver/build.sh. Only a test does that.
set -eu
fail() { echo "package.sh: $*" >&2; exit 1; }
usage() { echo "usage: package.sh [--output DIRECTORY] [--source] [--jobs N] [--stages DIRECTORY]" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
out=$root/target/packages
source=
jobs=2
stages=
while [ "$#" -gt 0 ]; do
    case $1 in
        --output) [ "$#" -ge 2 ] || usage; case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac; shift 2 ;;
        --stages) [ "$#" -ge 2 ] || usage; stages=$(CDPATH='' cd "$2" && pwd -P); shift 2 ;;
        --jobs) [ "$#" -ge 2 ] || usage; case $2 in ''|0*|*[!0-9]*) usage ;; esac; jobs=$2; shift 2 ;;
        --source) source=1; shift ;;
        *) usage ;;
    esac
done
case $(uname -m) in
    arm64|aarch64) cpu=aarch64 ;;
    x86_64|amd64) cpu=x86_64 ;;
    *) fail "no distribution for $(uname -m)" ;;
esac
case $(uname -s) in
    Darwin) target=$cpu-apple-darwin ;;
    Linux) target=$cpu-unknown-linux-musl ;;
    *) fail "no distribution for $(uname -s)" ;;
esac
cd "$root"
umask 022
export LC_ALL=C TZ=UTC
hash() { if command -v sha256sum >/dev/null 2>&1; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -c1-64; }
mkdir -p "$out"
tmp=$(mktemp -d "$out/.package.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "$target" = "$cpu-unknown-linux-musl" ]; then
    # Every link goes through this wrapper.
    printf '#!/bin/sh\nexec %s -static "$@"\n' "${CC:-cc}" > "$tmp/cc"
    chmod 755 "$tmp/cc"
    CC=$tmp/cc
    export CC
fi
export MAKOTO_INVENTORY="$tmp/inventory"
if [ -z "$stages" ]; then
    gzip -dc toolchain/seed.c.gz > "$tmp/seed.c"
    [ "$(hash "$tmp/seed.c")" = "$(cat toolchain/seed.sha256)" ] || fail 'the stored compiler has another digest'
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/seed.c" -o "$tmp/seed"
    JOBS=$jobs sh toolchain/driver/build.sh "$tmp/seed" "$tmp/tree"
    stages=$tmp/tree
else
    mkdir "$tmp/tree"
    cp -R "$stages/bin" "$stages/libexec" "$tmp/tree/"
    if [ -f "$stages/inventory" ]; then cp "$stages/inventory" "$tmp/inventory"; fi
fi

# Copy the files that a list names. No name has a blank.
copy() { # FROM LIST TO
    mkdir -p "$3"
    COPYFILE_DISABLE=1 tar -cf - -C "$1" -T "$2" | tar -xf - -C "$3"
}
# Pack every file below a directory. The names, the modes and the times do not
# depend on the host, and the owner is 0.
pack() { # DIRECTORY ARCHIVE
    (cd "$1" && find . -type f | sed 's#^\./##' | sort) > "$tmp/names"
    (cd "$1" && xargs touch -t 197001010000) < "$tmp/names"
    if tar --version 2>/dev/null | grep -q 'GNU tar'; then set -- "$1" "$2" --owner=0 --group=0 --numeric-owner
    else set -- "$1" "$2" --uid 0 --gid 0 --uname '' --gname ''; fi
    from=$1 to=$2
    shift 2
    COPYFILE_DISABLE=1 tar -cf "$tmp/archive.tar" --format ustar "$@" -C "$from" -T "$tmp/names"
    gzip -9n < "$tmp/archive.tar" > "$tmp/archive.gz"
    rm "$tmp/archive.tar"
    printf '%s  %s\n' "$(hash "$tmp/archive.gz")" "$to" > "$tmp/checksum"
    mv "$tmp/archive.gz" "$out/$to"
    mv "$tmp/checksum" "$out/$to.sha256"
    cat "$out/$to.sha256"
}

stage=$tmp/tree
for name in kamotsu makotoc; do [ -x "$stage/bin/$name" ] || fail "no bin/$name"; done
chmod 755 "$stage"/bin/* "$stage"/libexec/makoto/*
chmod 644 "$stage/libexec/makoto/kernel.core.json"
echo LICENSE > "$tmp/list"
copy "$root" "$tmp/list" "$stage"
{
    printf '%s\n' Exporter.lean Frontend.lean Replay.lean lakefile.toml lake-manifest.json lean-toolchain
    (cd formal/saniwa && find Saniwa -type f -name '*.lean' | sort)
} > "$tmp/list"
copy formal/saniwa "$tmp/list" "$stage/share/makoto/formal/saniwa"
find "$stage/LICENSE" "$stage/share" -type f -exec chmod 644 {} +
pack "$stage" "makoto-$target.tar.gz"

if [ -n "$source" ]; then
    [ -s "$tmp/inventory" ] || fail 'the build left no inventory'
    name=makoto-compiler-source
    top=$tmp/source/$name
    { cut -c67- "$tmp/inventory"; printf '%s\n' LICENSE toolchain/package.sh toolchain/seed.sha256; } | sort -u > "$tmp/list"
    copy "$root" "$tmp/list" "$top"
    # The digests are those of the build, so this finds a file that has
    # changed since then.
    (
        cd "$top"
        if command -v sha256sum >/dev/null 2>&1; then sha256sum -c "$tmp/inventory"; else shasum -a 256 -c "$tmp/inventory"; fi
    ) > "$tmp/checked" 2>&1 || { grep -v ': OK$' "$tmp/checked" >&2; fail 'a source has changed since the build'; }
    cp "$tmp/inventory" "$top/inventory.txt"
    find "$top" -type f ! -name '*.sh' -exec chmod 644 {} +
    find "$top" -type f -name '*.sh' -exec chmod 755 {} +
    pack "$tmp/source" "$name.tar.gz"
fi
