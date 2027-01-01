#!/bin/sh
# Compare the readers of keyed State replies and deployment bundles.
#   keyed.sh lookup|schema EXPORT [PROGRAM]
# EXPORT is a complete iroha or iroha_p2p trial. keyed_vectors.mkt writes the
# cases. The digests below are those of the vectors that the original Rust
# radix tree and resolver made, so other vectors are refused. PROGRAM is an
# earlier program of driver.sh for the same export, with PROGRAM-tests beside
# it. Its SOURCE_TREE has to be the source lock that this script prints first.
# BIN names the toolchain directory.
set -eu
export LC_ALL=C
usage() { echo "usage: keyed.sh lookup|schema EXPORT [PROGRAM]" >&2; exit 2; }
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then usage; fi
name=$1
case $name in
    lookup) expected="1172 single and 60 batch replies matched (6 accepted, 1232 with contracts)" ;;
    schema) expected="97 directory cases passed (15 accepted, 97 with contracts)" ;;
    *) usage ;;
esac
export=$(CDPATH='' cd "$2" && pwd -P)
program=${3:-}
case $program in ''|/*) ;; *) program=$PWD/$program ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
BIN=$(CDPATH='' cd "${BIN:-$root/target/toolchain}" && pwd -P)
export BIN
fail() { echo "keyed.sh: $1" >&2; exit 1; }
package=
for candidate in iroha iroha_p2p; do
    [ ! -f "$export/$candidate/Kamotsu.toml" ] || package=$candidate
done
[ -n "$package" ] || fail "expected a client or peer export"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-keyed.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sum() { digest=$(shasum -a 256); echo "${digest%% *}"; }

"$BIN/makoto-package" lock "$export/$package" > "$tmp/lock"
lock=sha256:$(sum < "$tmp/lock")
echo "Source lock $lock"
sh "$root/toolchain/build-tool.sh" "$BIN/makoto-seed" "$here/keyed_vectors.mkt" "$tmp/vectors" --std "crc64_xz sha256"
"$tmp/vectors" "$name" > "$tmp/cases"
if [ "$name" = lookup ]; then
    [ "$(sum < "$tmp/cases")" = 193898d371db8ca59a50bafc76614d46208ceace0baec2fd4c0d84855e117491 ] ||
        fail "review the keyed lookup vectors"
else
    # The case list names a file for each bundle, pin and directory. The
    # original digests are those of the list and of the files.
    "$tmp/vectors" schema-cases > "$tmp/list"
    "$tmp/vectors" schema-files > "$tmp/files"
    [ "$(sum < "$tmp/list")" = 0076e9c4412e7cd03833e9bdd474eeb2a73c4ce46df8503abc469867eea07341 ] ||
        fail "review the directory case inventory"
    [ "$(sum < "$tmp/files")" = f12b747ec4fe20d5b72e5f3c658e301e9b3b12450e9d7feccd83fd7f54c3e70e ] ||
        fail "review the Rust directory vectors"
fi
if [ -z "$program" ]; then
    program=$tmp/$name
    sh "$here/driver.sh" "$export/$package" "$lock" "$program" "$name"
fi
isolated() {
    mkdir -p "$tmp/home"
    (cd "$tmp" && env -i HOME="$tmp/home" TMPDIR="$tmp" PATH=/usr/bin:/bin:/usr/sbin:/sbin "$@")
}
# The transport tests need no peer. Deny any connection where the system can.
if command -v sandbox-exec > /dev/null 2>&1; then
    isolated sandbox-exec -p "(version 1) (allow default) (deny network*)" "$program-tests" < /dev/null
else
    isolated "$program-tests" < /dev/null
fi
if isolated "$program" --contract-control < /dev/null > "$tmp/control" 2>&1; then fail "contracts are not enforced"; fi
[ "$(cat "$tmp/control")" = "Makoto runtime check failed" ] || fail "unexpected control result"
# Some contracts recurse once for each byte of a frame.
# shellcheck disable=SC2016
isolated sh -c 'ulimit -s "$(ulimit -H -s)"; exec "$@"' driver "$program" "$lock" "$name" < "$tmp/cases" > "$tmp/output" ||
    fail "the program stopped: $(tail -n 1 "$tmp/output")"
[ "$(tail -n 1 "$tmp/output")" = "$expected" ] || fail "expected full coverage, not: $(tail -n 1 "$tmp/output")"
cat "$tmp/output"
