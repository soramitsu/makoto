#!/bin/sh
# Repair a small file and refuse others. The retired semantics_bits.py gave
# the expected patch. Its result on sail.c of Sail 0.19 is in the README.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/bit_repair
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
cat >sail.c <<'END'
#include "sail.h"

fbits fast_sign_extend(const fbits op, const uint64_t n, const uint64_t m)
{
     return op;
}

fbits update_fbits(const fbits op, const uint64_t n, const fbits bit)
{
     if ((bit & 1) == 1) {
          return op | (bit << n);
     } else {
          return op & ~(bit << n);
     }
}

void length_lbits(sail_int *rop, const lbits op)
{
}
END
cat >want <<'END'
--- a/lib/sail.c
+++ b/lib/sail.c
@@ -7,11 +7,8 @@
 
 fbits update_fbits(const fbits op, const uint64_t n, const fbits bit)
 {
-     if ((bit & 1) == 1) {
-          return op | (bit << n);
-     } else {
-          return op & ~(bit << n);
-     }
+     const fbits mask = UINT64_C(1) << n;
+     return (bit & 1) == 1 ? op | mask : op & ~mask;
 }
 
 void length_lbits(sail_int *rop, const lbits op)
END
"$reader" patch sail.c | cmp want -
"$reader" repair sail.c >repaired
mkdir -p a/lib
cp sail.c a/lib/
(cd a && patch -s -p1 <../want)
cmp repaired a/lib/sail.c

refuse() {
    code=0
    # With set -e, Bash 3.2 gives a missing program the status 1.
    (set +e; "$reader" "$@" >partial 2>reason; exit $?) || code=$?
    test "$code" = 1 && test ! -s partial
}
changed() {
    for mode in repair patch; do
        refuse "$mode" "$1"
        grep -Fxq 'single bit primitive changed' reason
    done
}
changed repaired
cat sail.c sail.c >twice
changed twice
sed 's/bit << n/bit<<n/' sail.c >spaces
changed spaces
sed "s/\$/$(printf '\r')/" sail.c >returns
changed returns
: >empty
changed empty
refuse other sail.c
refuse repair missing
echo 'Matched the repair and its patch and refused five other files.'
finished=yes
