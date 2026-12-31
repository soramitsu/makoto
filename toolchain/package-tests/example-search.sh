# examples/search: a binary search, and one whose interval does not shrink.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
through search
must grep -q '^id = "search::binary_search#s2.termination.1"$' search/Kamotsu.lock
note 'The lower end stays at the middle'
example search stalled
once stalled/src/search.mkt 'lo = mid + 1;' 'lo = mid;'
refuse stalled search 'search::binary_search#s2.termination.1'
