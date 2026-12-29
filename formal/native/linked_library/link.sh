#!/bin/sh
# Keep each loader check in a fresh process. This also catches a stale
# dyld mapping if the same scratch path has been linked more than once.
set -eu
[ "$#" = 4 ] || exit 2
src=$1
out=$2
flags=$3
scratch=$4
set --
while IFS= read -r flag; do set -- "$@" "$flag"; done < "$flags"
cc "$@" "$src" -o "$out"
# Finalize the load command in the existing header space before signing.
install_name_tool -id @rpath/library.dylib "$out"
codesign --sign - --identifier "$out" --timestamp=none "$out"
codesign --verify --strict "$out"
if [ "$(uname -s)" = Darwin ] && [ "$(uname -m)" = arm64 ]; then
    cc -x c - -o "$scratch/probe" <<'C'
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (lib && dlsym(lib, "makoto_core_entries")) return 0;
    fprintf(stderr, "%s\n", dlerror());
    return 1;
}
C
    "$scratch/probe" "$PWD/$out"
fi
