# A program, evidence and packages that do not belong to the certificate, a
# stale lock and a stricter policy.
. "$here/lib-gate.sh"
fresh 'one byte of the program changed'
at=$(($(wc -c < presented/transfer) / 2))
byte=$(od -An -tu1 -j "$at" -N 1 presented/transfer | tr -d ' ')
# shellcheck disable=SC2059
printf "\\$(printf %o $((byte ^ 1)))" | dd of=presented/transfer bs=1 seek="$at" conv=notrunc 2> /dev/null
must test "$(cmp -l presented/transfer release/transfer | wc -l)" -eq 1
verify transfer

fresh 'evidence at the limit of the profile, with the wrong digest'
must test "$(flat $certificate | sed -n 's/^\.toolchain\.saniwa_profile //p')" = '"saniwa/0.1"'
first=presented/transfer.evidence/$(flat $certificate | sed -n 's/^\.obligations\[0\]\.evidence "sha256:\(.*\)"$/\1/p')
must test -f "$first"
# At the 128 MiB limit the digest is checked. One more byte must be
# refused on size before reading the object into memory.
dd if=/dev/zero of="$first" bs=1 count=1 seek=134217727 2> /dev/null
must test "$(wc -c < "$first")" -eq 134217728
verify transfer

fresh 'evidence beyond the limit of the profile'
must test -f "$first"
dd if=/dev/zero of="$first" bs=1 count=1 seek=134217728 2> /dev/null
must test "$(wc -c < "$first")" -eq 134217729
verify transfer

# The evidence of an overflow goal for the postcondition of another goal, with
# the envelope of the postcondition, so that only the kernel can refuse it,
# and with its own envelope.
flat release/transfer.ofuda > all
target=$(sed -n 's/^\.obligations\[[0-9]*\]\.id "\(.*postcondition\.1.*\)"$/\1/p' all | head -1)
goal_of() { sed -n "s/^\\.obligations\\[$(index_of release/transfer.ofuda "$1")\\]\\.goal //p" all; }
for source in $(sed -n 's/^\.obligations\[[0-9]*\]\.id "\(.*overflow\.1\)"$/\1/p' all); do
    [ "$(goal_of "$source")" = "$(goal_of "$target")" ] || break
done
must test "$(goal_of "$source")" != "$(goal_of "$target")"
given=release/transfer.evidence/$(evidence_of release/transfer.ofuda "$source")
fresh "the evidence of $source for $target"
cp "$given" rebound
graft rebound "set .goal.id \"$target\"
set .goal.digest $(goal_of "$target")"
present $certificate "$target" rebound
verify transfer
fresh 'the same with the envelope of the other goal'
present $certificate "$target" "$given"
verify transfer

fresh 'a specification that changed, with the same meaning'
copy transfer spec-changed
once spec-changed/src/bank.spec.mkt 'old(to) + amount <= u64::MAX' 'old(to) + amount <= 18446744073709551615'
verify spec-changed

# Something assumed anywhere is refused by a release of the package, and the
# certificate of the package without it does not describe it.
assumed() { # NAME TEXT
    fresh "$1"
    copy transfer "$1"
    once "$1/src/main.mkt" '#[test]
fn insufficient' "$2

#[test]
fn insufficient"
    json --package "$1" build --release --unreviewed
    brief
    unpublished "$1"
    verify "$1"
}
assumed assume-in-uncalled-helper 'fn helper() {
    assume false;
}'
assumed unused-axiom 'axiom nothing(n: int)
    ensures n == n;'

note 'one more obligation under --locked'
copy transfer stale
once stale/src/main.mkt '#[test]
fn insufficient' '#[test]
fn extra() {
    assert 1 + 1 == 2;
}

#[test]
fn insufficient'
cp stale/Kamotsu.lock before
json --package stale build --release --unreviewed --locked
if grep -q '"component":"Producer"' "$log/$step.out"; then echo "$0: something was proved" >&2; exit 1; fi
brief
must cmp before stale/Kamotsu.lock

fresh 'a policy that asks for more examples'
printf '[specification]\npositive_examples = 3\n' > Kotowari.toml
verify transfer --policy Kotowari.toml
