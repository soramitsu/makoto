#!/bin/sh
# Compare the actual arithmetic checker with the independently verified S0
# inventory. The stream covers the input, definition prefix and four groups
# of 9, 11, 6 and 23 obligations in that order.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
kernel=$here/../crates/kamotsu/src/native_proof/kernel.mkt
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-verifier-kernel.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
"$lift" < "$kernel" > "$pkg/src/main.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
test "${hash%% *}" = 95685caaff3b2d2ae515e9095833b50e170a4d0976e116f7d56a4da7a9233ebf
"$bin/makoto-derive" replay-stream "$work/source" > "$work/stream"
echo 'makoto-stream-replay/1 49 sha256:44ea59ead350d27dfbcb521fb84d99bc3cfa09cfc0adf0b3ddea8fc399e9e949' | cmp - "$work/stream"

reject() {
    sed "$2" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then
        echo "Missing mutation for $1" >&2
        exit 1
    fi
    for mode in inventory-full replay-stream; do
        rc=0
        "$bin/makoto-derive" "$mode" "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
        test "$rc" = 1
        test ! -s "$work/bad"
        grep -Fq "Cannot establish main::$1#" "$work/err"
    done
}
reject add_at '/if sum\[i\] > 0xffffffff {/,/}/d'
reject add_at 's/if sum\[i\] > 0xffffffff/if sum[i] > 18446744073709551615u64/'
reject greater '/if i > 7 {/,/}/d'
reject contradiction '/if small_positive > 18446744073709551615u64/,/}/d'
reject contradiction '/if small_negative > 18446744073709551615u64/,/}/d'
echo 'Matched 49 kernel obligations and refused five guard mutations in both modes.'
