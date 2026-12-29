#!/bin/sh
# Open only the Ofuda and the digest-named evidence requested by Makoto.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case $1 in octet|transfer) pkg=$1;; *) exit 2;; esac
case $2 in /*) zip=$2;; *) zip=$PWD/$2;; esac
if [ -n "${S1_SERVICE_DRIVER:-}" ]; then
    driver=$S1_SERVICE_DRIVER
else
    sh "$here/build.sh" "$tmp"
    driver=$tmp/target/debug/s1_service
fi
if [ -z "${S1_CONTRACTS:-}" ]; then S1_CONTRACTS=$(sh "$here/../service_build.sh" s1_contracts "$tmp"); fi
# Read a single snapshot. The Makoto ZIP reader checks for repeated
# member names and validates the local headers, lengths and CRCs.
cp "$zip" "$tmp/archive"
"$S1_CONTRACTS" member "$tmp/archive" "$pkg.ofuda" > "$tmp/doc"
if [ -n "${S1_PACKAGE_OFUDA:-}" ]; then cmp "$S1_PACKAGE_OFUDA" "$tmp/doc"; fi
"$driver" keys "$pkg" "$tmp/doc" > "$tmp/keys"
mkdir "$tmp/receipts"
while IFS= read -r digest; do
    case $digest in *[!0-9a-f]*) exit 1;; esac
    [ "${#digest}" = 64 ] || exit 1
    "$S1_CONTRACTS" member "$tmp/archive" "$pkg.evidence/$digest" > "$tmp/receipts/$digest"
done < "$tmp/keys"
cmp "$zip" "$tmp/archive"
if [ "$pkg" = transfer ]; then mkdir "$4"; fi
"$driver" "$pkg" "$tmp/doc" "$tmp/receipts" "$3" "$4"
