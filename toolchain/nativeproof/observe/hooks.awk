# Print a module with the additions of hooks.txt.
#   awk -v module=NAME -f hooks.awk hooks.txt NAME.mkt
# With module=- the names of the modules are printed instead.
FNR == 1 { file++ }
file == 1 && /^#/ && !count { next }
file == 1 && /^@@ / {
    name = substr($0, 4)
    count++
    where[count] = name
    side = 1
    if (module == "-" && !(name in listed)) { listed[name] = 1; print name }
    next
}
file == 1 && $0 == "==" { side = 2; next }
file == 1 { text[count, side] = text[count, side] $0 "\n"; next }
{ body = body $0 "\n" }
END {
    if (module == "-") exit 0
    for (i = 1; i <= count; i++) {
        if (where[i] != module) continue
        made++
        # The text can start or end inside a line.
        before = substr(text[i, 1], 1, length(text[i, 1]) - 1)
        after = substr(text[i, 2], 1, length(text[i, 2]) - 1)
        at = index(body, before)
        if (before == "" || !at || index(substr(body, at + 1), before)) {
            print "hooks.awk: missing or ambiguous place in " module ": " before > "/dev/stderr"
            exit 1
        }
        body = substr(body, 1, at - 1) after substr(body, at + length(before))
    }
    if (!made) { print "hooks.awk: nothing to add to " module > "/dev/stderr"; exit 1 }
    printf "%s", body
}
