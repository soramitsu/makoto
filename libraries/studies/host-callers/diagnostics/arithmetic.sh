#!/bin/sh
# Recheck the decimal model in Decimal.lean with Lean 4.30.0 and leanchecker.
#   sh arithmetic.sh EXPORT
# EXPORT is a linked iroha export. The digests pin the itoa sources that were
# compared with the model by hand. The script translates nothing and issues no
# native proof.
set -eu
if [ "$#" -ne 1 ]; then
    echo "usage: $0 EXPORT" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
sources=$1/itoa/src
while read -r digest file; do
    if [ "$(shasum -a 256 < "$sources/$file" | cut -d ' ' -f 1)" != "$digest" ]; then
        echo "Review the arithmetic model against the changed $file" >&2
        exit 1
    fi
done <<'PINS'
b023302900d5e6f38264596ac49d2503ef7952641f1c6a81b759aa867f008d0f itoa.mkt
ed2fcc6a6144537a41a698da0500730227b5f70404ab85024db372f5cfaaa19d itoa.proof.mkt
ccf43962dc3e83ff09eaa793da871007f1d888e69eb47bd498a7e95fb49646b1 itoa.spec.mkt
PINS
if ! command -v lean > /dev/null || ! command -v leanchecker > /dev/null; then
    echo "Lean 4.30.0 and leanchecker required for the maintainer audit" >&2
    exit 1
fi
case $(lean --version) in
    "Lean (version 4.30.0,"*) ;;
    *) echo "Expected Lean 4.30.0" >&2; exit 1 ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/itoa.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/Decimal.lean" "$work/"
cd "$work"
LEAN_PATH=$work
LEAN_NUM_THREADS=1
export LEAN_PATH LEAN_NUM_THREADS
lean -DautoImplicit=false -DwarningAsError=true -o Decimal.olean Decimal.lean
leanchecker Decimal
echo "Checked the reviewed decimal model for signed and unsigned 64-bit and 128-bit inputs"
