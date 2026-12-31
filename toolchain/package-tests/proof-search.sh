# examples/search: every goal is proved, its modules are released as a library,
# and a loop that does not advance is refused.
. "$here/lib-proof.sh"
example_library search search
example_defect search search 'lo = mid + 1;' 'lo = mid;'
