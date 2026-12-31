# The programs of language 0.1 keep the Core digests that the 0.1 front end
# gave them (kotowari/09 section 7, S2-22). The digests in service-digests.txt
# are those of its `front end checked` line. Norito and the libraries it links
# are taken from their Git objects, at the revisions in
# libraries/export-sources.toml.
. "$here/lib.sh"
digest() { # NAME PACKAGE
    grep -q 'makoto = "0\.1\.0"' "$2/Kamotsu.toml" || { echo "$0: $1 has no 0.1.0 manifest" >&2; exit 1; }
    note "$1 $(sha < "$2/Kamotsu.toml" | cut -c1-16)"
    json --package "$2" audit
    awk '/"kind":"status"/ && match($0, /Core sha256:[0-9a-f]+/) { print substr($0, RSTART, RLENGTH) } /"kind":"diagnostic"/' "$log/$step.out" > "$log/kept"
    mv "$log/kept" "$log/$step.out"
}
for name in search transfer fill mask codec divrem ledger; do
    copy "$root/examples/$name" "$name"
    digest "examples/$name" "$name"
done
for name in norito sha2 simdutf8; do
    revision=$(awk -v name="[libraries.$name]" '$0 == name { on = 1; next } /^\[/ { on = 0 } on && /^revision/ { gsub(/.*= *"|".*/, ""); print }' "$root/libraries/export-sources.toml")
    [ "$(git -C "$root/libraries/$name" cat-file -t "$revision" 2> /dev/null)" = commit ] ||
        skip "because the checkout libraries/$name does not have the revision $revision"
    mkdir "$name"
    git -C "$root/libraries/$name" archive --format=tar "$revision" > "$name.tar"
    tar -xf "$name.tar" -C "$name"
done
digest libraries/norito norito
