#!/bin/sh
# Keep large SAT refutations compressed in a finished proof directory.
#   proof_store.sh pack DIR         compress each refutation.lrat in DIR
#   proof_store.sh unpack GZ OUT    restore the exact bytes for a replay
# Run pack only on a directory the caller has just produced, after every
# check that reads the raw proofs. Compression adds no trust: Lean and the
# independent RUP checker still check whatever unpack returns.
set -eu
# gzip records the size modulo 4 GiB. Keep a larger proof uncompressed and
# stop unpacking there. The environment can lower this limit, never raise it.
limit=4294967295
if [ "${MAKOTO_PROOF_LIMIT:-$limit}" -lt "$limit" ]; then limit=$MAKOTO_PROOF_LIMIT; fi

# Decompress one file. Report gzip's own status on descriptor 3, since the
# shell only returns the status of the last command in a pipeline.
expand() {
    rc=0
    gzip -dc < "$1" 2>/dev/null || rc=$?
    echo "$rc" >&3
}

digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi
}

# Succeed if gzip accepts the whole file and it holds exactly these bytes.
# Compare digests because the macOS cmp is very slow when it reads a pipe.
holds() {
    expected=$(digest < "$2") && [ -n "$expected" ] || return 1
    result=$( { expand "$1" | digest; } 3>&1 )
    [ "$result" = "0
$expected" ]
}

case "${1:-}:$#" in
pack:2)
    [ -d "$2" ] || { echo "not a directory: $2" >&2; exit 2; }
    # Smaller proofs save little. Symbolic links are never followed.
    find "$2" -type f -name refutation.lrat -size +128 -size -8388608 -print0 |
        xargs -0 -n 1 -P 4 sh "$0" --file
    ;;
--file:1) ;; # GNU xargs runs once even without input.
--file:2)
    proof=$2
    packed=$proof.gz
    # A replay supplies the archive's compressed copy. Reuse it if it matches.
    if [ -f "$packed" ] && holds "$packed" "$proof"; then
        rm -f "$proof"
        exit 0
    fi
    new=$packed.$$
    trap 'rm -f "$new"' EXIT
    trap 'exit 1' HUP INT TERM
    if gzip -n -4 -c < "$proof" > "$new" && holds "$new" "$proof"; then
        mv -f "$new" "$packed"
        rm -f "$proof"
    else
        rm -f "$packed"
        echo "Kept the uncompressed proof $proof" >&2
    fi
    ;;
unpack:3)
    result=$( { expand "$2" | head -c "$((limit+1))" > "$3" || echo unwritten >&3; } 3>&1 )
    if [ "$result" != 0 ] || [ "$(wc -c < "$3")" -gt "$limit" ]; then
        : > "$3"
        echo "damaged or oversized compressed proof: $2" >&2
        exit 1
    fi
    ;;
*)
    echo 'usage: proof_store.sh pack DIR | unpack GZ OUT' >&2
    exit 2
    ;;
esac
