#!/bin/sh
# Check POLYVAL and GHASH in unreviewed releases of their own.
#   check_field_hashes.sh KAMOTSU PROOFS EXPORT [--native|--sanitize]
# EXPORT is a client or peer export, whose patches of both libraries are used
# here with their 0.1 manifests. PROOFS is the program of ../proofs.sh.
# --native also runs the cases as native code, and --sanitize adds
# AddressSanitizer and ThreadSanitizer on Apple ARM64.
set -eu
export LC_ALL=C
usage() { echo "usage: check_field_hashes.sh KAMOTSU PROOFS EXPORT [--native|--sanitize]" >&2; exit 2; }
if [ "$#" != 3 ] && [ "$#" != 4 ]; then usage; fi
case ${4:-} in ''|--native|--sanitize) ;; *) usage ;; esac
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
export=$(CDPATH='' cd "$3" && pwd -P)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fields.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# check NAME GOALS CASES TREE  GHASH includes the twelve examples of POLYVAL.
check() {
    mkdir "$tmp/$1"
    for part in polyval "$1"; do
        [ -d "$tmp/$1/$part" ] || (cd "$export" && tar -cf - --exclude "$part/target" --exclude "$part/Kamotsu.lock" "$part") > "$tmp/package.tar"
        [ -d "$tmp/$1/$part" ] || tar -xf "$tmp/package.tar" -C "$tmp/$1"
    done
    sh "$here/../qualify.sh" "$tool" "$proofs" "$tmp/$1/$1" "$2" "$3" --profile makoto-linear/3 ${mode:+"$mode"}
    tree=$("$proofs" goals "$tmp/$1/coverage.json" "$1" makoto-linear/3 | head -n 1)
    [ "$tree" = "$4" ] || { echo "check_field_hashes.sh: $1 has other sources, $tree" >&2; exit 1; }
    sh "$here/../zero.sh" "$tool" "$proofs" "$tmp/$1/$1" "$1::update_padded_range#s26.bounds.1"
}
mode=${4:-}
check polyval 183 12 sha256:a5e88b96deaa465b6d0e9a6d851b21a976a5c8df4f14023d4ecc448c2b4d5ae6
check ghash 253 22 sha256:553b16e7dfa5e90dac67355a826a5e6ffb718db2b5cd0bd5f17b0f1abc16ac0e
