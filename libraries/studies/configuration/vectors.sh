#!/bin/sh
# Compare the TOML reader with the recorded answers to 2,016 queries.
#   vectors.sh [--sources DIRECTORY] [--kamotsu FILE] [--answers NEW_FILE]
# The reader is that of the exported configuration library. DIRECTORY is such
# an export. Without it, PYTHON runs the exporter at the pins of
# revisions.json. The reader program is vectors.mkt without its contracts,
# built with the toolchain in BIN. With FILE that prover instead builds the
# program of the library. vector_cases.mkt makes the queries and compares.
# NEW_FILE keeps the answers of the reader.
set -eu
export LC_ALL=C
usage() { echo "usage: vectors.sh [--sources DIRECTORY] [--kamotsu FILE] [--answers NEW_FILE]" >&2; exit 2; }
fail() { echo "vectors.sh: $1" >&2; exit 1; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
sources=
tool=
answers=
while [ "$#" -gt 0 ]; do
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage; fi
    case $1 in
        --sources) [ -d "$2" ] || fail "no directory $2"; sources=$(CDPATH='' cd "$2" && pwd -P) ;;
        --kamotsu)
            tool=$(absolute "$2")
            if [ ! -f "$tool" ] || [ ! -x "$tool" ]; then fail "no program $2"; fi
            ;;
        --answers)
            answers=$(absolute "$2")
            if [ -e "$answers" ] || [ -L "$answers" ]; then fail "$2 exists"; fi
            ;;
        *) usage ;;
    esac
    shift 2
done
bin=$(CDPATH='' cd "${BIN:-$root/target/toolchain}" && pwd -P) || fail "no toolchain"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-vectors.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/../prover.sh"
# pinned FILE SHA-256 DESCRIPTION
pinned() {
    digest=$(shasum -a 256 < "$1")
    [ "${digest%% *}" = "$2" ] || fail "changed $3"
}

if [ -z "$sources" ]; then
    sources=$tmp/export
    "${PYTHON:-python3}" -B "$here/../../checkout.py" --export-services iroha_config_base "$sources" > "$tmp/exported" ||
        fail "the exporter stopped with status $?"
    # The digest of each package after its patch, or as it was pinned
    awk -F '"' '
        /^  "/ { name = $2; digest = "" }
        $2 == "sha256" && digest == "" { digest = $4 }
        $2 == "after" { digest = $4 }
        /^  }/ { print name, digest, "exported" }' "$here/revisions.json" | sort > "$tmp/pinned"
    sort "$tmp/exported" | diff "$tmp/pinned" - >&2 || fail "other packages than in revisions.json"
fi
copy_packages "$sources" "$tmp/sources"
package=$tmp/sources/toml/conformance
# vector_documents.tsv holds the documents of this program.
[ -f "$package/compare.py" ] || fail "no TOML corpus in the export"
pinned "$package/compare.py" 89810b1c244c5c8e25c5d7670e6daecfad59a9bb22d44d693da8bf9d020e6e8b "TOML corpus in the export"
pinned "$here/vectors.txt" bea8c2e2d563524800da3240f37e935ffdd1ea52bcc0b8e37165270a3d77df4d "recorded answers"

sh "$root/toolchain/build-tool.sh" "$bin/makoto-seed" "$here/vector_cases.mkt" "$tmp/cases" \
    --std "bytes byte_index byte_buffer file_buffer fs path file_args"
"$tmp/cases" queries "$here/vector_documents.tsv" > "$tmp/queries"
pinned "$tmp/queries" 4e39e4c127482dcdc287bf56013a3948881b94073a1518e10e358f387acede61 queries
if [ -n "$tool" ]; then
    (cd "$package" && isolated "$tool" build) >&2
    reader=$package/target/debug/toml_vectors
else
    # Contracts recurse for each byte, and one document has 31,658. diagnostics.sh
    # checks the contracts of this library.
    cp "$here/vectors.mkt" "$package/src/main.mkt"
    reader=$tmp/reader
    BIN=$bin CONTRACTS=erased sh "$here/../program.sh" "$package" "$reader"
fi
"$reader" < "$tmp/queries" > "$tmp/answers" || fail "the reader stopped with status $?"
[ -z "$answers" ] || cp "$tmp/answers" "$answers"
"$tmp/cases" compare "$here/vector_documents.tsv" "$here/vectors.txt" "$tmp/answers"
