# A check without approval keeps the base that it compiled, with a receipt. An
# approved check does not use that copy, and one that is refused withdraws its
# receipt.
. "$here/lib-recheck.sh"

# Without the pinned Lean neither part passes. Each says so, and check.sh ends
# with status 3. A host without Lean shows that by itself.
for part in lean-recheck lean-recheck-base; do
    ended=0
    ELAN_HOME="$work/absent" PATH=/usr/bin:/bin sh "$here/check.sh" --program "$tool" $part > "$log/absent" 2>&1 || ended=$?
    must test "$ended" = 3
    must grep -qx "package-tests $part: SKIPPED, because the pinned Lean 4.30.0 is not installed" "$log/absent"
    note "$part without the pinned Lean: skipped, status 3"
done

new_package app
approve app check
note 'without approval'
status=0
"$tool" --message-format json --package app check > said 2> errors || status=$?
must test "$status" = 0
silent '"kind":"kernel-recheck"'
kept=$(bases app)
must test "$(echo "$kept" | wc -l | tr -d ' ')" = 1
must test -f "$kept"
receipt=$(receipt_of "$kept")
must test -f "$receipt"
note 'one base is kept, with its receipt'

# A command that tried the copy would find another module than the receipt
# says, compile it again and issue the receipt anew.
note 'approved, with a changed module in the copy'
module=${kept%/*}/MakotoPkg/Goals.olean
cp "$module" module
byte=$(od -An -tu1 -N 1 "$module" | tr -d ' ')
# shellcheck disable=SC2059
printf "\\$(printf %o $((byte ^ 1)))" | dd of="$module" bs=1 conv=notrunc 2> /dev/null
must test "$(cmp -l "$module" module | wc -l | tr -d ' ')" = 1
inode() { ls -i "$1" | awk '{ print $1 }'; }
earlier=$(inode "$receipt")
held held
watch keep_it app check --expect-plan "$approved"
passes
must test "$(inode "$receipt")" = "$earlier"
must test "$(bases app)" = "$kept"
must test "$(receipt_of "$kept")" = "$receipt"
issued_none
note 'the copy and its receipt are as they were'
cat module > "$module"

note 'refused'
contents() { find "${kept%/*}" -type f | LC_ALL=C sort | tr '\n' '\0' | xargs -0 openssl dgst -sha256; }
contents > before
held held
early app check --expect-plan "$approved"
must test -f "$receipt"
watch later app check --expect-plan "$approved"
late "$withdrawn"
must test ! -e "$receipt"
must test "$(bases app)" = "$kept"
contents | must cmp - before
issued_none
note 'the receipt is withdrawn, and the copy is as it was'
rm "$added"
