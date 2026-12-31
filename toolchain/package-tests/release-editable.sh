# A release of version 3: what it names, that it is verified in place and
# built again with the same bytes, and that it is refused with another lock,
# without a lock, with changed sources, and with a changed object of leaf.
. "$here/lib-editable.sh"
root_=first/app
release $root_ app
said "version 3 binds source lock $bound; verify it in place in " "\"source_lock\":\"$bound\""
kept=$certificate
grep '"kind":"release"' said > record
must test "$(LC_ALL=C ls "$out" | tr '\n' ' ')" = 'app app.evidence app.ofuda '
flat "$certificate" > parts
must grep -qxF '.ofuda 3' parts
must grep -qxF ".sources.lock \"$bound\"" parts
sed -n 's/^\.sources\.files\[[0-9]*\]\.path //p' parts | record 'the sources that it names'
sed -n 's/^\.obligations\[[0-9]*\]\.id //p' parts | record 'its goals'
verify $root_
said "is the certificate's source lock" '"outcome":"accepted"'
accepted $root_ --expect-source-lock "$bound"
other=sha256:$(printf '%064d' 0)
verify $root_ --expect-source-lock "$other"
said "$bound" "$other" --expect-source-lock 'refused at verification step 2'
not_compiled
note 'The same release from the lock alone'
cp "$certificate" certificate
release $root_ app --locked
must cmp "$certificate" certificate
must test "$certificate" = "$kept"
grep '"kind":"release"' said | must cmp - record

note 'Without the source lock'
lock=$root_/Kamotsu.sources.lock
cp $lock lock
rm $lock
refused_early $root_ Kamotsu.sources.lock 'does not exist' 'version 3' "$bound"
for format in 1 2; do
    note "A pinned lock of format $format with the same package"
    {
        printf 'format = %s\nroot = "leaf"\n\n[packages.leaf]\n' $format
        cat "$pins/leaf-1.0.0"
        printf '\n[edges.leaf]\n'
        [ $format = 1 ] || printf '\n[registry]\nname = "example"\nindex_digest = "%s"\nroot_requirement = "^1"\n\n[registry.versions]\nleaf = "1.0.0"\n' \
            "$("$tool" registry digest "$repos/index.toml")"
    } > $lock
    refused_early $root_ Kamotsu.sources.lock 'format 1 or 2' "$(lock_of $root_)" "$bound"
done
cp lock $lock
accepted $root_

note 'A source beside the root changes'
source=first/local/src/local.mkt
cp $source source
echo '// edited after the release' >> $source
verify $root_
said 'refused at verification step 4' sources
cp source $source
accepted $root_
note 'A file of leaf changes in the objects'
echo 'different documentation' > "$root_/objects/$leaf/README"
verify $root_
said 'refused at verification step 2' leaf SHA-256
if grep -q inventoried said; then echo "$0: the sources were read first" >&2; exit 1; fi
