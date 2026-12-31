# Shorten the JSON records of kamotsu to one line each. Status lines are left
# out. Obligations that are proved are only counted, unless every=1. Records
# of other kinds, and lines that are no records, stay as they are.
#
# The members of a record, by name. Values keep their JSON form.
function members(s,    i, c, depth, text, from, key) {
    split("", part)
    depth = 0
    for (i = 1; i <= length(s); i++) {
        c = substr(s, i, 1)
        if (text) {
            if (c == "\\") i++
            else if (c == "\"") text = 0
        } else if (c == "\"") text = 1
        else if (c == "{" || c == "[") { if (++depth == 1) from = i + 1 }
        else if (c == ":" && depth == 1) { key = substr(s, from + 1, i - from - 2); from = i + 1 }
        else if (c == "," && depth == 1) { part[key] = substr(s, from, i - from); from = i + 1 }
        else if ((c == "}" || c == "]") && --depth == 0) part[key] = substr(s, from, i - from)
    }
}
function plain(s) { return s ~ /^"/ ? substr(s, 2, length(s) - 2) : s }
function number(s, name) { return match(s, "\"" name "\":[0-9]+") ? substr(s, RSTART + length(name) + 3, RLENGTH - length(name) - 3) : "" }
function place(s,    file) {
    if (s == "null" || s == "") return ""
    file = match(s, /"file":"[^"]*"/) ? substr(s, RSTART + 8, RLENGTH - 9) : "?"
    return " at " file ":" number(s, "line") ":" number(s, "column")
}
/^\{.*"kind":"status"/ { next }
/^\{.*"kind":"obligation"/ {
    members($0)
    state = plain(part["status"])
    total[state]++
    seen++
    if (every || state != "proved")
        print state " " plain(part["class"]) " " plain(part["id"]) " at " plain(part["span"]) \
            (part["reason"] == "null" || part["reason"] == "" ? "" : ": " plain(part["reason"]))
    next
}
/^\{.*"kind":"diagnostic"/ {
    members($0)
    print plain(part["severity"]) " " plain(part["code"]) place(part["location"]) ": " plain(part["message"])
    if (part["labels"] != "[]" && part["labels"] != "") print "  labels " part["labels"]
    if (part["notes"] != "[]" && part["notes"] != "") print "  notes " part["notes"]
    next
}
# `test`: allocations and tasks are left out, a failure keeps its record.
/^\{.*"kind":"(test|example)"/ && /"passed":true/ {
    members($0)
    print plain(part["kind"]) " " plain(part["mode"]) " " plain(part["name"]) (part["skipped"] == "true" ? " skipped" : " passed")
    next
}
{ print }
END {
    if (seen) {
        # The known states first, in a fixed order.
        line = "obligations:"
        n = split("proved open failed", order, " ")
        for (i = 1; i <= n; i++) if (order[i] in total) { line = line " " total[order[i]] " " order[i]; delete total[order[i]] }
        for (state in total) line = line " " total[state] " " state
        print line
    }
}
