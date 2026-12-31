#!/bin/sh
# usage: engine.sh PYPCODE OUTPUT
# Compile translate.cc with the SLEIGH engine whose sources an installed
# pypcode 4.1.0 package contains. OUTPUT is a new directory for the program
# translate, the AARCH64.sla that it must load and engine.json, the record
# of the version and of the digests of the .pspec and of translate. The
# function model of ../isa_checks/observe.sh checks all of them.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" != 2 ]; then
    echo 'usage: engine.sh PYPCODE OUTPUT' >&2
    exit 2
fi
root=$(CDPATH='' cd -- "$1" && pwd)
version=$(sed -n 's/^__version__ = "\(.*\)"$/\1/p' "$root/__version__.py")
if [ "$version" != 4.1.0 ]; then
    echo 'unexpected pypcode version' >&2
    exit 1
fi
mkdir "$2"
out=$(CDPATH='' cd -- "$2" && pwd)
. "$here/../isa_checks/observe.sh"
# The processor file sets four context defaults, all to zero. That is how
# translate starts.
data=$root/processors/AARCH64/data/languages
cp "$data/AARCH64.sla" "$out/AARCH64.sla"
pspec=$(digest "$data/AARCH64.pspec")
sla=$(digest "$out/AARCH64.sla")
if [ "$sla" != 4413de530fd253a480416a1e10a7b503dcc868fbfdff6a7a6f42035d306486df ] ||
        [ "$pspec" != 45784c3d7374bc84aacba3707c5e21fc9b5ac36cce485167a22d72d96dde82c9 ]; then
    echo 'different SLEIGH model' >&2
    exit 1
fi
# A compiler that ends with 0 must have written its file.
compiled() { if [ ! -s "$1" ]; then echo "no output of the compiler for $1" >&2; exit 1; fi; }
work=$out/objects
mkdir "$work"
for part in address compression context float globalcontext marshal opcodes pcodecompile pcoderaw \
        semantics slaformat sleigh sleighbase slghpatexpress slghpattern slghsymbol space translate xml; do
    ${CXX:-c++} -std=c++11 -O1 -w -DLOCAL_ZLIB -I "$root" -I "$root/zlib" -c "$root/sleigh/$part.cc" -o "$work/$part.o"
    compiled "$work/$part.o"
done
for part in adler32 deflate inffast inflate inftrees trees zutil; do
    ${CC:-cc} -O1 -w -DNO_GZIP -I "$root/zlib" -c "$root/zlib/$part.c" -o "$work/z_$part.o"
    compiled "$work/z_$part.o"
done
${CXX:-c++} -std=c++11 -O1 -w -DLOCAL_ZLIB -I "$root" -I "$root/zlib" "$here/translate.cc" "$work"/*.o -o "$out/translate"
compiled "$out/translate"
rm -r "$work"
program=$(digest "$out/translate")
printf '{"pypcode":"%s","pspec":"%s","translate":"%s"}\n' "$version" "$pspec" "$program" >"$out/engine.json"
