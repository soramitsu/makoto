# Changes to the echo server that a review of its specification found: each
# breaks a public postcondition, although the approved review stays the same.
. "$here/lib-package.sh"
example echo
json --package echo check
review=$(member review_digest)
brief
must test -n "$review"
mutant() { # FILE TEXT NEW_TEXT
    example echo
    note "$1"
    pkg=. changing=$1
    change "$2" "$3"
    json --package echo check --expect-review "$review"
    brief
}
# Include the source indentation in each edit, as recorded by change().
mutant net/src/lines.mkt '    let mut i: usize = 0;' '    if limit > 0 && data.len() > 0 && data[0] == 120 { return 0; }
    let mut i: usize = 0;'
mutant echo/src/echo.mkt '    let mut v: u32 = 0;' '    if digits.len() == 2 { return None; }
    let mut v: u32 = 0;'
mutant echo/src/echo.mkt 'if candidate <= r { candidate } else { r }' 'if candidate <= r { candidate } else { 0 }'
# The body of send_all from its first statement to the end of the function.
body=$(awk '/^    let mut sent: usize = 0;$/ { on = 1 } on && /^}$/ { exit } on { print }' "$root/examples/0.2/echo/src/main.mkt")
must test -n "$body"
mutant echo/src/main.mkt "$body" '    0'
note 'A send while the lock is held'
example echo
changing=src/main.mkt
change '        stats.with_lock(|st: &mut Stats| record(&mut st, got, put));
' '        stats.with_lock(|st: &mut Stats| { let echoed: i64 = os_send(conn, &buf, 0, 1, 0); record(&mut st, got, put) });
'
refused echo
