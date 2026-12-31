# `assume false` in a helper that nothing calls, row 9 of kotowari/06-bootstrap.md
# section 4: the ledger is refused before anything is proved.
. "$here/lib.sh"
. "$here/lib-soundness.sh"
name=assume_in_uncalled_helper
fixture $name
json --package $name check
json --package $name audit
json --package $name build --release --unreviewed
if grep -Eq '"component":"(Producer|Saniwa)"' "$log/$step.out"; then echo "$0: something was proved" >&2; exit 1; fi
unpublished $name
