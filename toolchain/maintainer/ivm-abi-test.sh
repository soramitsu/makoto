#!/bin/sh
# Keep the original tests and all specification companions in their export order.
set -eu
package=${1:?supply the package driver}
checked=${2:?supply the checked compiler}
catalog=${3:?supply the catalog of pinned exports}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-iroha.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
matches() {
    count=$(grep -c "$1" "$2" || :)
    if [ "$count" -ne "$3" ]; then
        printf 'Wrong count for %s in %s. Expected %s and found %s.\n' "$1" "$src" "$3" "$count" >&2
        exit 1
    fi
}
library() {
    src=$catalog/$1
    printf 'makoto-seed/1 sha256:%s\n' "$5" > "$tmp/pin"
    "$package" lock "$src" > "$tmp/lock"
    cmp "$tmp/pin" "$tmp/lock"
    "$package" locked "$src" "$tmp/pin" > "$tmp/input"
    matches '^#file ' "$tmp/input" "$2"
    matches '^#\[test\]' "$tmp/input" "$3"
    matches '^example ' "$tmp/input" "$4"
    "$package" build-locked "$src" "$tmp/pin" > "$tmp/seed.c"
    "$checked" < "$tmp/input" > "$tmp/checked.c"
    matches '^m_bool admitted=1;' "$tmp/checked.c" "$4"
    for mode in seed checked; do
        matches '^f_[0-9][0-9]*_.*();$' "$tmp/$mode.c" "$3"
        "${CC:-cc}" -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$tmp/$mode.c" -o "$tmp/run"
        (cd "$tmp" && ./run </dev/null)
    done
    printf '%s passed %s unit tests in both modes and %s checked examples. Module count %s.\n' "$1" "$3" "$4" "$2"
}
library ivm_abi 20 46 20 436ddd8dfa21da1ed0cc2faa9f195fb90d3b138e2608032a89ca7af6131c083d
library ivm_artifact_admission 42 117 182 75ad108435f454595a417b4ec3c240b91d81365271bcdb2adac3251d70b57dfe
