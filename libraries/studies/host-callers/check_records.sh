#!/bin/sh
# Check the version dispatch and compact record modules in a library of their own.
#   check_records.sh KAMOTSU PROOFS EXPORT [--native|--sanitize]
# EXPORT is a complete client or peer export. PROOFS is the program of
# ../proofs.sh. --native also runs the cases as native code, and --sanitize
# adds AddressSanitizer and ThreadSanitizer on Apple ARM64. The verifier must
# also refuse zero weights for a count.
set -eu
export LC_ALL=C
usage() { echo "usage: check_records.sh KAMOTSU PROOFS EXPORT [--native|--sanitize]" >&2; exit 2; }
if [ "$#" != 3 ] && [ "$#" != 4 ]; then usage; fi
case ${4:-} in ''|--native|--sanitize) ;; *) usage ;; esac
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
export=$(CDPATH='' cd "$3" && pwd -P)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-records.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

for part in norito sha2 simdutf8; do
    (cd "$export" && tar -cf - --exclude "$part/target" --exclude "$part/Kamotsu.lock" "$part") > "$tmp/package.tar"
    tar -xf "$tmp/package.tar" -C "$tmp"
done
package=$tmp/record_reader
mkdir -p "$package/src"
cat > "$package/Kamotsu.toml" <<'END'
[package]
name = "record_reader"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["version_wire", "compact_record"]

[dependencies]
norito = { path = "../norito" }
END
cp "$export"/iroha_version/src/version_wire.*mkt "$export"/iroha_data_model/src/compact_record.*mkt "$package/src/"
# The version and record goals, and those of the three dependencies.
sh "$here/../qualify.sh" "$tool" "$proofs" "$package" 2980 234 ${4:+"$4"}
tree=$("$proofs" goals "$tmp/coverage.json" record_reader makoto-linear/4 | head -n 1)
if [ "$tree" != sha256:7b6d824fe58339c36d572a3edba92b7af19200a641e87689d04d3c27cc887c89 ]; then
    echo "check_records.sh: other sources of the record reader, $tree" >&2
    exit 1
fi
sh "$here/../zero.sh" "$tool" "$proofs" "$package" compact_record::count#s11.overflow.1
