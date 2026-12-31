#!/bin/sh
# Build Makoto drivers against the modules of an exported host trial.
#   driver.sh PACKAGE SOURCE_TREE NEW_PROGRAM NAME ...
# The checked compiler turns every contract of the linked modules into a
# runtime check and refuses a contract that it cannot check. NEW_PROGRAM
# holds the named drivers and runs one with NEW_PROGRAM SOURCE_TREE NAME.
# NEW_PROGRAM-tests runs the original tests and examples of every linked
# module. BIN names the toolchain directory.
#
# The checked compiler stops a contract that recurses deeper than 1024. The
# line `// Depth: N` in a driver raises this limit for NEW_PROGRAM, never for
# NEW_PROGRAM-tests. Run such a driver with a large stack.
set -eu
export LC_ALL=C
if [ "$#" -lt 4 ]; then echo "usage: driver.sh PACKAGE SOURCE_TREE NEW_PROGRAM NAME ..." >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
package=$(CDPATH='' cd "$1" && pwd -P)
tree=$2
out=$3
shift 3
bin=${BIN:-"$here/../../../../target/toolchain"}
fail() { echo "driver.sh: $1" >&2; exit 1; }
case $tree in sha256:*[!0-9a-f]*) fail "invalid source tree" ;; sha256:*) ;; *) fail "invalid source tree" ;; esac
[ "${#tree}" = 71 ] || fail "invalid source tree"
for path in "$out" "$out-tests"; do
    if [ -e "$path" ] || [ -L "$path" ]; then fail "$path exists"; fi
done
for name do
    case $name in ''|trial*|*[!a-z0-9_]*) fail "invalid driver name" ;; esac
    [ -f "$here/$name.mkt" ] || fail "no driver named $name"
done
depth=1024
for name do
    wanted=$(sed -n 's#^// Depth: \([0-9][0-9]*\)$#\1#p' "$here/$name.mkt")
    if [ "${wanted:-0}" -gt "$depth" ]; then depth=$wanted; fi
done

tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-driver.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$bin/makoto-package" lock "$package" > "$tmp/lock"
"$bin/makoto-package" locked "$package" "$tmp/lock" > "$tmp/linked"
# Keep only the modules that the drivers reach. Every kept section stays byte
# for byte the same, except for a comparison that an accessor file restates.
# The private accessors follow the implementation.
awk -v here="$here" -v tree="$tree" -v drivers="$*" -v examples="$tmp/examples" -v direct="$tmp/direct" \
    -f "$here/driver.awk" "$tmp/linked" > "$tmp/source"
"$bin/makoto-checked" < "$tmp/source" > "$tmp/program.c"
# The compiler marks each example that it cannot check. An accessor file must
# name exactly these examples and call the functions in a test of its own.
awk '/unsupported Makoto example at byte [0-9]+$/ { print $NF }' "$tmp/program.c" > "$tmp/unsupported"
awk -v places="$tmp/unsupported" '
    BEGIN { while ((getline at < places) > 0) left[at] = 1 }
    /^#(file|spec|proof) / { name = $2 }
    offset in left { text = name; open = 1; delete left[offset] }
    open { text = text " " $0 }
    open && /;$/ { gsub(/ +/, " ", text); print text; open = 0 }
    { offset += length($0) + 1 }
    END { for (at in left) { print "no example at byte " at; exit 1 } }
' "$tmp/source" | sort > "$tmp/open"
sort "$tmp/direct" | cmp -s - "$tmp/open" || {
    sort "$tmp/direct" | diff - "$tmp/open" >&2 || :
    fail "the compiler and the accessor files disagree about the examples called directly"
}
[ $(($(grep -c '^m_bool admitted=1;' "$tmp/program.c") + $(grep -c . "$tmp/open" || :))) = "$(cat "$tmp/examples")" ] ||
    fail "an example was not admitted"
# Some closures reach the TLS transport, whose tests have no peer, or a key
# that signs with BLS. The comparisons call neither. BLS links the same static
# archives as toolchain/maintainer/libraries.sh.
libraries=
if grep -q '^#include <blst.h>$' "$tmp/program.c"; then
    if [ -z "${MAKOTO_BLST_PREFIX:-}" ] || [ -z "${OPENSSL_PREFIX:-}" ]; then
        fail "this driver needs MAKOTO_BLST_PREFIX and OPENSSL_PREFIX"
    fi
    libraries="-I$MAKOTO_BLST_PREFIX/include -I$OPENSSL_PREFIX/include $MAKOTO_BLST_PREFIX/lib/libblst.a"
    if grep -q '^#include <openssl/ssl.h>$' "$tmp/program.c"; then libraries="$libraries $OPENSSL_PREFIX/lib/libssl.a"; fi
    libraries="$libraries $OPENSSL_PREFIX/lib/libcrypto.a"
elif grep -q '^#include <openssl/' "$tmp/program.c"; then
    prefix=${OPENSSL_PREFIX:-}
    if [ -z "$prefix" ] && command -v pkg-config >/dev/null 2>&1; then
        prefix=$(pkg-config --variable=prefix openssl 2>/dev/null || :)
    fi
    if [ -n "$prefix" ]; then libraries="-I$prefix/include -L$prefix/lib"; fi
    libraries="$libraries -lssl -lcrypto"
fi
link() {
    # The prefix must hold no spaces, as in toolchain/maintainer/iroha-test.sh.
    # shellcheck disable=SC2086
    "${CC:-cc}" -std=c11 "${OPTIMIZE:--O2}" -pthread -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" $libraries
}
link -DMAKOTO_TEST "$tmp/program.c" -o "$tmp/tests"
if [ "$depth" != 1024 ]; then
    limits=$(grep -c '^check(depth<1024 && ' "$tmp/program.c" || :)
    sed "s/^check(depth<1024 && /check(depth<$depth \&\& /" "$tmp/program.c" > "$tmp/deep.c"
    [ "$limits" -gt 0 ] && ! grep -q 'depth<1024' "$tmp/deep.c" &&
        [ "$(grep -c "^check(depth<$depth && " "$tmp/deep.c")" = "$limits" ] ||
        fail "the compiler writes its depth limit in another way"
    mv "$tmp/deep.c" "$tmp/program.c"
fi
link "$tmp/program.c" -o "$tmp/driver"
# The program must stop at a false contract before its answers count.
if "$tmp/driver" --contract-control > "$tmp/control" 2>&1; then fail "contracts are not enforced"; fi
[ "$(cat "$tmp/control")" = "Makoto runtime check failed" ] || fail "unexpected control result"
mv "$tmp/tests" "$out-tests"
mv "$tmp/driver" "$out"
