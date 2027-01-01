# One index after another: what `registry diff`, `fetch`, `update` and `audit`
# say about records that were added, changed, withdrawn or removed. The cases
# are those of the Rust registry tests (continuity, audit) at revision 48cecfbf.
# shellcheck disable=SC2046
. "$tests/lib.sh"
. "$tests/orders.sh"
older=../up/older.toml
offered() { index "$repos/older.toml" "$@"; }
# The first index, and the lock that it gives.
started() {
    offered "$@"
    json fetch $(reviewed $older) --root root --version ^1
    keep
}
# `registry diff` with one of the files, and then the other, reversed.
differ() {
    json registry diff $older $index
    before=$step code=$status
    backward $older older.toml
    json registry diff older.toml $index
    if [ "$status" = "$code" ] && cmp -s "$log/$before.out" "$log/$step.out"; then note 'The same'; else note 'Not the same'; fi
    rm -f older.toml
}
objects() { if [ -e objects ]; then note 'Something was acquired'; else note 'Nothing was acquired'; fi; }

begin added 'A release is added, and one is withdrawn with a notice'
put root 1.0.0 leaf@^1
put leaf 1.0.0
cd control
started root-1.0.0 leaf-1.0.0
put leaf 1.1.0
printf 'yanked = true\nadvisory = "upgrade"\n' >> "$pins/leaf-1.0.0"
offer root-1.0.0 leaf-1.0.0 leaf-1.1.0
differ
run registry diff $older $index
for more in '' "--previous-index $older"; do
    # shellcheck disable=SC2086
    both fetch $(reviewed $index) $more
    # shellcheck disable=SC2086
    run fetch $(reviewed $index) $more
    # shellcheck disable=SC2086
    update leaf --preview $more
done
kept

begin previous 'The index before, for a release that is not selected'
put root 1.0.0 'leaf@*'
put leaf 1.0.0
put leaf 2.0.0
cp pins/leaf-2.0.0 kept-pin
echo 'yanked = true' >> pins/leaf-2.0.0
cd control
started root-1.0.0 leaf-1.0.0 leaf-2.0.0
cp ../kept-pin "$pins/leaf-2.0.0"
amend leaf-2.0.0 sha256 "$(printf '%064d' 0 | tr 0 b)"
offer root-1.0.0 leaf-1.0.0 leaf-2.0.0
mv objects saved
differ
for words in fetch 'update leaf --preview' "update leaf --apply $none"; do
    for file in $older $index; do
        # shellcheck disable=SC2086
        both $words $(reviewed $index) --previous-index "$file"
        kept
        objects
    done
done

begin rewritten 'Records whose content changed, and one that is gone'
put root 1.0.0 leaf@^1
put leaf 1.0.0
cd control
started root-1.0.0 leaf-1.0.0
mv objects saved
cp "$pins/leaf-1.0.0" ../kept-pin
while read -r field value; do
    cp ../kept-pin "$pins/leaf-1.0.0"
    if [ "$field" = none ]; then offer root-1.0.0
    else
        amend leaf-1.0.0 "$field" "$value"
        offer root-1.0.0 leaf-1.0.0
    fi
    differ
    fetch
    update leaf --preview
    update leaf --apply $none
    kept
    objects
done << 'PINS'
revision aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
sha256 bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
url https://github.com/elsewhere/leaf.git
none -
PINS

begin advisory 'Notices are a part of the digest of an index'
# The digest of the first index was published before there were notices.
mkdir -p pins
printf 'url = "https://github.com/soramitsu/makoto-sha2.git"\nrevision = "b6d8dbc248bc61a219b3a70238fa664677696983"\nsha256 = "cca5848df52dfe334ee01713e741722006c0d11e9e96728f06701b9694830235"\n' > pins/sha2-0.1.0
cp pins/sha2-0.1.0 pins/sha2-0.2.0
cd control
offer sha2-0.1.0
run registry digest $index
offer sha2-0.1.0 sha2-0.2.0
run registry digest $index
cp "$pins/sha2-0.1.0" plain
echo 'advisory = "upgrade now"' >> "$pins/sha2-0.1.0"
offer sha2-0.1.0 sha2-0.2.0
run registry digest $index
backward $index turned.toml
run registry digest turned.toml
for blank in '' '   '; do
    { cat plain; printf 'advisory = "%s"\n' "$blank"; } > "$pins/sha2-0.1.0"
    offer sha2-0.1.0
    json registry digest $index
done

begin removed 'An index without any release'
put root 1.0.0 leaf@^1
put leaf 1.0.0
cd control
offered root-1.0.0 leaf-1.0.0
offer
differ
run registry diff $older $index

begin origin 'A name keeps its origin'
put root 1.0.0 'leaf@*'
put leaf 1.0.0
cd control
started root-1.0.0 leaf-1.0.0
put leaf 2.0.0
amend leaf-2.0.0 url https://github.com/elsewhere/leaf.git
offer root-1.0.0 leaf-2.0.0
differ
run registry diff $older $index
fetch
offer root-1.0.0 leaf-1.0.0 leaf-2.0.0
differ
backward $index turned.toml
json registry diff $older turned.toml

begin plain 'An audit without an index'
package . demo -
json audit
run audit
for words in stray '--root a' --preview '--apply digest' --online '--catalog catalog.toml' '--pin a=1.0.0' '--previous-index old.toml'; do
    # shellcheck disable=SC2086
    run audit $words
    # shellcheck disable=SC2086
    run audit --index unused.toml $words
done

begin audited 'An audit with an index'
put root 1.0.0 leaf@^1
put leaf 1.1.0
cd control
started root-1.0.0 leaf-1.1.0
json audit
json audit --index $older
mkdir Kamotsu.lock
json audit
json audit --index $older
rmdir Kamotsu.lock
cp "$pins/leaf-1.1.0" ../kept-pin
for field in 'yanked = true' 'advisory = "incorrect length check"'; do
    { cat ../kept-pin; echo "$field"; } > "$pins/leaf-1.1.0"
    offer root-1.0.0 leaf-1.1.0
    backward $index turned.toml
    json audit --index turned.toml --expect-index "$("$tool" registry digest $older)"
    json audit $(reviewed turned.toml)
    run audit --index turned.toml
done
echo 'yanked = true' >> "$pins/root-1.0.0"
offer root-1.0.0
mv objects ../offline
json audit --index $index

begin notices 'The notices of both selections in a preview'
put root 1.0.0 leaf@^1
put leaf 1.0.0
cd control
started root-1.0.0 leaf-1.0.0
printf 'yanked = true\nadvisory = "upgrade to 1.1"\n' >> "$pins/leaf-1.0.0"
put leaf 1.1.0
echo 'advisory = "review feature X"' >> "$pins/leaf-1.1.0"
offer root-1.0.0 leaf-1.0.0 leaf-1.1.0
update leaf --preview
run update leaf --preview $(reviewed $index)

begin exact 'The versions of exact pins come from their manifests'
put leaf 1.1.0
catalog up/sources.toml leaf-1.1.0
cd control
json fetch --root leaf --catalog ../up/sources.toml
echo 'advisory = "update recommended"' >> "$pins/leaf-1.1.0"
offer leaf-1.1.0
json audit --index $index
