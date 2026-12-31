#!/bin/sh
# usage: test.sh [EXECUTABLE]
# Specialize a small unit with the layout of the emitted C.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${1:-$tmp/grouped_source}
if [ "$#" = 0 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
cd "$tmp"
cat >emitted <<'C'
static mk_s3 mk_fn7(const mk_slice_uint8_t *v0) {
    return mk_fn7(v0,1);
}
__attribute__((visibility("default"))) mk_s3 makoto_batch(mk_s1 *v0,
    uint64_t v1) {
    uint64_t v2 = v1;
    return mk_fn7(v0,
        v1,v2);
}
int last(void) { return 1; }
C
printf 'static int fast;\n' >header
{
    sed -n 1,3p emitted
    printf 'static int fast;\n\n'
    sed -n 4,6p emitted
    echo '    return vector_batch(v0,v1,v2,v3,v4,v5,v6,v7,v8);'
    sed -n 9,10p emitted
} >grouped
before=$(digest emitted) after=$(digest grouped)
"$bin" emitted "$before" header "$after" | cmp - grouped
refuse() {
    reason=$1
    shift
    code=0
    "$bin" "$@" >out 2>why || code=$?
    test "$code" = 1
    test ! -s out
    test "$(cat why)" = "$reason"
}
refuse 'unexpected Makoto release' emitted "$after" header "$after"
refuse 'changed specialization' emitted "$before" header "$before"
cat emitted emitted >twice
refuse 'ambiguous batch entry' twice "$(digest twice)" header "$after"
sed '4s/default/hidden/' emitted >hidden
refuse 'ambiguous batch entry' hidden "$(digest hidden)" header "$after"
sed '7s/mk_fn7/mk_fn8/' emitted >other
refuse 'missing scalar call' other "$(digest other)" header "$after"
echo 'grouped source: ok'
finished=yes
