# Certificates of versions 1 and 2, from the same packages by path and from
# leaf as a pinned root, are refused beside a lock that they do not name.
. "$here/lib-editable.sh"
library paths/app app "$from_local"
library paths/local local "leaf = {path = '../leaf'}"
library paths/leaf leaf ''
release paths/app app
if grep -q '"source_lock"' said; then echo "$0: a release by path names a lock" >&2; exit 1; fi
flat "$certificate" > parts
must grep -qxF '.ofuda 1' parts
if grep -q '^\.sources\.lock' parts; then echo "$0: a certificate by path names a lock" >&2; exit 1; fi
note 'version 1, without a source lock'
accepted paths/app
refused_early first/app "$bound" Kamotsu.sources.lock 'version 1 certificate does not bind'

note 'leaf as a pinned root'
mkdir pinned
# The arguments have no blanks.
# shellcheck disable=SC2046
json --package pinned fetch $(reviewed "$repos/index.toml") --root leaf --version ^1
pinned=$(member source_lock)
must test ${#pinned} = 71
note 'Version 1 beside the pinned lock'
refused_early pinned "$pinned" Kamotsu.sources.lock 'version 1 certificate does not bind'
release pinned leaf
said "\"source_lock\":\"$pinned\""
flat "$certificate" | must grep -qxF '.ofuda 2'
must test -e "$out/leaf.sources"
note 'version 2, with the sources beside it'
refused_early first/app "the project selects source lock $bound, but the certificate binds $pinned"
