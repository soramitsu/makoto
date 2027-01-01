# The Core of the acceptance packages is, byte by byte, what the toolchain of
# language 0.1 wrote (crates/makoto-core/tests/golden). NORITO can name the
# package norito, the one of `libraries/checkout.py --export-release norito`.
. "$here/lib.sh"
golden=$root/crates/makoto-core/tests/golden
same() { # NAME DIRECTORY
    copy "$2" "$1"
    "$makotoc" emit-core "$1" > "$1.json" 2> "$log/core" || { note "makotoc emit-core $1 is refused"; return 0; }
    if cmp -s "$1.json" "$golden/$1.core.json"; then note "$1: $(wc -c < "$1.json" | tr -d ' ') bytes are the same"
    else note "MISMATCH: $1 has another Core"; fi
    # The digest is that of the text without its last line break.
    printf %s "$(cat "$1.json")" > text
    found="$1 sha256:$(digest_of core text)"
    if grep -q -x -F "$found" "$golden/digests.txt"; then note "$1: the digest is the same"
    else note "MISMATCH: $1 has another digest"; fi
}
for name in codec divrem fill ledger mask search transfer; do same $name "$root/examples/$name"; done
if [ -n "${NORITO:-}" ]; then same norito "$NORITO"; fi
