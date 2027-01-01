# A window of a vector that is not empty, lent to a function that needs one
# byte. The goal has a profile of its own. Evidence that names another
# identity, profile or form is refused, and so is an empty window.
. "$here/lib-proof.sh"
one_module slices slices makoto-linear/4 << 'END'

fn take(a: &mut [u8]) requires a.len() > 0 {}
fn test(q: &mut Vec<u8>) requires q.len() == 6 { take(&mut q[2..4]); }
END
kind=makoto-linear/4-vector-slice/1
coverage slices
cp rows first
id=$(awk -v kind=$kind '$5 == kind { print $1 }' rows)
must test "$(echo "$id" | grep -c .)" = 1
native_release slices slices
evidence_has "$id" ".profile \"$kind\"" '.prepared true'
with_evidence 'not prepared' "$id" 'drop .prepared'
with_evidence 'another profile' "$id" "set .profile \"${kind}x\""
with_evidence 'another identity' "$id" "set .id \"${id}x\""
without_weights "$id"
note 'An empty window'
once slices/src/window.mkt 'q[2..4]' 'q[2..2]'
coverage slices
must test "$(open_rows)" = "$id"
must test "$(ID=$id awk '$1 == ENVIRON["ID"] { print $6 }' rows)" != "$(ID=$id awk '$1 == ENVIRON["ID"] { print $6 }' first)"
json --package slices build --release --unreviewed
brief
