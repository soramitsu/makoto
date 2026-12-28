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
unzip -Z1 "$zip" > "$tmp/list"
sort "$tmp/list" | uniq -d > "$tmp/repeated"
if [ -s "$tmp/repeated" ]; then echo 'duplicate archive member' >&2; exit 1; fi
unzip -p "$zip" "$pkg.ofuda" > "$tmp/doc"
if [ -n "${S1_PACKAGE_OFUDA:-}" ]; then cmp "$S1_PACKAGE_OFUDA" "$tmp/doc"; fi
"$driver" keys "$pkg" "$tmp/doc" > "$tmp/keys"
mkdir "$tmp/receipts"
while IFS= read -r digest; do
    case $digest in *[!0-9a-f]*) exit 1;; esac
    [ "${#digest}" = 64 ] || exit 1
    unzip -p "$zip" "$pkg.evidence/$digest" > "$tmp/receipts/$digest"
done < "$tmp/keys"
if [ "$pkg" = transfer ]; then mkdir "$4"; fi
"$driver" "$pkg" "$tmp/doc" "$tmp/receipts" "$3" "$4"
