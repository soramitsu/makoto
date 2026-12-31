# The checklist of the services profile, examples/0.2/DEFINITION-OF-DONE.md, has
# all its items and names checks that exist. No tool takes part. CHECKLIST can
# name another copy of the page.
. "$here/lib.sh"
page=${CHECKLIST:-$root/examples/0.2/DEFINITION-OF-DONE.md}
# The scripts that a page names in backticks, one in a line, without the
# blocks of commands. A name can come more than once.
scripts() { # PAGE
    awk '/^```/ { block = !block; next } !block' "$1" | awk 'BEGIN { RS = "`" } NR % 2 == 0' | grep -E '^[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)+\.(sh|py)$' || :
}
missing() { # PAGE
    scripts "$1" | sort -u | while read -r script; do [ -f "$root/$script" ] || echo "$script"; done
}
items() { # PAGE: the items from 1 to 14 that it does not have
    for item in 1 2 3 4 5 6 7 8 9 10 11 12 13 14; do grep -Eq "^\\| ${item}a? \\|" "$1" || echo "$item"; done
}
named=$(scripts "$page" | wc -l | tr -d ' ')
missing "$page" > absent
if [ -s absent ]; then echo "$0: there is no" >&2; cat absent >&2; exit 1; fi
if [ "$named" -lt 40 ]; then echo "$0: only $named scripts are named" >&2; exit 1; fi
must test -z "$(items "$page")"
note 'every script on the page is there, it names 40 or more, and it has the items 1 to 14'
# The same page with a name of nothing, and without an item.
first=$(scripts "$page" | sed -n 1p)
NAME=$first awk '{ while ((at = index($0, "`" ENVIRON["NAME"] "`"))) $0 = substr($0, 1, at) "toolchain/no-such-check.sh" substr($0, at + length(ENVIRON["NAME"]) + 1) } 1' "$page" > changed
must test "$(missing changed)" = toolchain/no-such-check.sh
grep -Ev '^\| 9 \|' "$page" > changed
must test "$(items changed)" = 9
note 'a script that is not there and an item that is missing are found'
