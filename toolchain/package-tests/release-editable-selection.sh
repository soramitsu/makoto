# Two checkouts whose compiled sources are the same, and whose locks differ:
# leaf from another commit of the same version, and the same commit from
# another index. A certificate of one is refused in the other.
. "$here/lib-editable.sh"
release first/app app
flat "$certificate" > one
first=$certificate first_artifact=$artifact
cp "$pins/leaf-1.0.0" original

note 'Another commit, where only the README differs'
publish_leaf 'revised documentation'
if grep '^revision' original | grep -qxFf - "$pins/leaf-1.0.0"; then echo "$0: the same commit" >&2; exit 1; fi
index "$repos/revised.toml" leaf-1.0.0
checkout second "$repos/revised.toml"
second=$(lock_of second/app)
must test "$second" != "$bound"
table first/app registry.versions > versions
must test -s versions
table second/app registry.versions | must cmp - versions
release second/app app
flat "$certificate" > two
grep -E '^\.sources\.(tree|files)' one > linked
must test -s linked
grep -E '^\.sources\.(tree|files)' two | must cmp - linked
must grep -qxF ".sources.lock \"$bound\"" one
must grep -qxF ".sources.lock \"$second\"" two
note 'both link the same bytes, and only the locks differ'
certificate=$first artifact=$first_artifact
refused_early second/app "the project selects source lock $second (" Kamotsu.sources.lock "), but the certificate binds $bound"
accepted first/app

note 'The same commit in an index with an advisory'
cp original "$pins/leaf-1.0.0"
echo "advisory = 'review the README'" >> "$pins/leaf-1.0.0"
index "$repos/advised.toml" leaf-1.0.0
must test "$("$tool" registry digest "$repos/advised.toml")" != "$("$tool" registry digest "$repos/index.toml")"
checkout third "$repos/advised.toml"
third=$(lock_of third/app)
table first/app packages.leaf > packages
must test -s packages
table third/app packages.leaf | must cmp - packages
table first/app registry | grep '^index_digest' > digests
must test -s digests
if table third/app registry | grep -qxFf digests; then echo "$0: the same index" >&2; exit 1; fi
refused_early third/app "the project selects source lock $third (" Kamotsu.sources.lock "), but the certificate binds $bound"
