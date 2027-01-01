#!/bin/sh
# Build a relocatable distribution from this source tree, for this host or for
# Windows.
#   package.sh [--output DIRECTORY] [--source] [--jobs N] [--windows] [--stages DIRECTORY]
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
#
# On Windows this runs in the shell of Git, and WINDOWS_CC names the compiler
# as toolchain/host/windows/cc says. The archive is makoto-TARGET.zip. Its
# programs end in .exe, need no C runtime beside them, and it has no verifier
# of the Lean profile. --windows builds it on another system, where CC compiles
# the compiler and WINDOWS_CC the programs.
# --stages takes finished programs, and the file inventory, from a directory
# with the layout of driver/build.sh. Only a test does that.
set -eu
fail() { echo "package.sh: $*" >&2; exit 1; }
usage() { echo "usage: package.sh [--output DIRECTORY] [--source] [--jobs N] [--windows] [--stages DIRECTORY]" >&2; exit 2; }
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
out=$root/target/packages
source=
jobs=2
stages=
windows=
while [ "$#" -gt 0 ]; do
    case $1 in
        --output) [ "$#" -ge 2 ] || usage; case $2 in /*) out=$2 ;; [A-Za-z]:[/\\]*) out=$(cygpath -u -- "$2") ;; *) out=$PWD/$2 ;; esac; shift 2 ;;
        --stages) [ "$#" -ge 2 ] || usage; stages=$(CDPATH='' cd "$2" && pwd -P); shift 2 ;;
        --jobs) [ "$#" -ge 2 ] || usage; case $2 in ''|0*|*[!0-9]*) usage ;; esac; jobs=$2; shift 2 ;;
        --source) source=1; shift ;;
        --windows) windows=1; shift ;;
        *) usage ;;
    esac
done
cd "$root"
# A level from the environment is for test builds and never for a distribution.
unset OPTIMIZE || :
host_cc=${CC:-cc}
case $(uname -s) in MINGW*|MSYS*|CYGWIN*) windows=1; host_cc=$root/toolchain/host/windows/cc ;; esac
if [ -n "$windows" ]; then
    CC=$root/toolchain/host/windows/cc
    export CC
    # The shell can be a program for another processor than the compiler's.
    cpu=$(printf '#if defined(__aarch64__)\naarch64\n#elif defined(__x86_64__)\nx86_64\n#endif\n' | "$CC" -E -P -x c - | tr -d '[:space:]')
    case $cpu in aarch64|x86_64) ;; *) fail 'WINDOWS_CC compiles for another processor' ;; esac
    target=$cpu-pc-windows-msvc
else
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
fi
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
    host_cc=$CC
fi
export MAKOTO_INVENTORY="$tmp/inventory"
if [ -z "$stages" ]; then
    gzip -dc toolchain/seed.c.gz > "$tmp/seed.c"
    [ "$(hash "$tmp/seed.c")" = "$(cat toolchain/seed.sha256)" ] || fail 'the stored compiler has another digest'
    "$host_cc" -std=c11 -O2 -Werror=return-type "$tmp/seed.c" -o "$tmp/seed"
    HOST_CC=$host_cc JOBS=$jobs sh toolchain/driver/build.sh "$tmp/seed" "$tmp/tree"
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
exe=
if [ -n "$windows" ]; then exe=.exe; fi
for name in kamotsu makotoc; do [ -x "$stage/bin/$name$exe" ] || fail "no bin/$name$exe"; done
chmod 755 "$stage"/bin/* "$stage"/libexec/makoto/*
chmod 644 "$stage/libexec/makoto/kernel.core.json"
echo LICENSE > "$tmp/list"
copy "$root" "$tmp/list" "$stage"
chmod 644 "$stage/LICENSE"
if [ -n "$windows" ]; then
    # A name that a program imports ends in a zero byte. A C runtime that has
    # to be installed first would make the archive useless on a new system.
    for path in "$stage"/bin/* "$stage"/libexec/makoto/*.exe; do
        if tr '\0\n' '\n ' < "$path" | grep -Eiq '(vcruntime|msvcp|msvcr)[0-9][0-9a-z_]*\.dll$'; then
            fail "${path##*/} needs the dynamic C runtime"
        fi
    done
    (cd "$stage" && find . -type f | sed 's#^\./##' | sort) > "$tmp/names"
    sh toolchain/zip.sh "$stage" "$tmp/names" "$tmp/archive.zip"
    printf '%s  %s\n' "$(hash "$tmp/archive.zip")" "makoto-$target.zip" > "$tmp/checksum"
    mv "$tmp/archive.zip" "$out/makoto-$target.zip"
    mv "$tmp/checksum" "$out/makoto-$target.zip.sha256"
    cat "$out/makoto-$target.zip.sha256"
else
    {
        printf '%s\n' Exporter.lean Frontend.lean Replay.lean lakefile.toml lake-manifest.json lean-toolchain
        (cd formal/saniwa && find Saniwa -type f -name '*.lean' | sort)
    } > "$tmp/list"
    # The program compares each of these files with the one it carries.
    (cd formal/saniwa && find . -name .lake -prune -o -type f ! -name ScreenTest.lean -print) | sed 's#^\./##' | sort > "$tmp/carried"
    sort "$tmp/list" | cmp -s - "$tmp/carried" || fail 'the Lean files to install are not the ones that toolchain/recipe/archive.sh carries'
    copy formal/saniwa "$tmp/list" "$stage/share/makoto/formal/saniwa"
    find "$stage/share" -type f -exec chmod 644 {} +
    pack "$stage" "makoto-$target.tar.gz"
fi

if [ -n "$source" ]; then
    [ -s "$tmp/inventory" ] || fail 'the build left no inventory'
    name=makoto-compiler-source
    top=$tmp/source/$name
    { cut -c67- "$tmp/inventory"; printf '%s\n' LICENSE toolchain/package.sh toolchain/zip.sh toolchain/seed.sha256; } | sort -u > "$tmp/list"
    copy "$root" "$tmp/list" "$top"
    # The digests are those of the build, so this finds a file that has
    # changed since then.
    (
        cd "$top"
        if command -v sha256sum >/dev/null 2>&1; then sha256sum -c "$tmp/inventory"; else shasum -a 256 -c "$tmp/inventory"; fi
    ) > "$tmp/checked" 2>&1 || { grep -v ': OK$' "$tmp/checked" >&2; fail 'a source has changed since the build'; }
    cp "$tmp/inventory" "$top/inventory.txt"
    find "$top" -type f ! -name '*.sh' ! -path '*/windows/cc' -exec chmod 644 {} +
    find "$top" -type f \( -name '*.sh' -o -path '*/windows/cc' \) -exec chmod 755 {} +
    pack "$tmp/source" "$name.tar.gz"
fi
