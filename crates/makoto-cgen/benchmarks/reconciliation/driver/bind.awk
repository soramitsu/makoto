# Give each unbound host function the call of the same name in host.c.
# A slice or vector becomes its pointer and length. Refuse other shapes.
BEGIN {
    wanted = "batch second one report close lifetime payment_window maintenance_window time " \
        "watch unwatch request released events arm disarm place place_words frame"
    total = split(wanted, name, " ")
    for (i = 1; i <= total; i++) expected["host_" name[i]] = 1
}
/^m_u64 f_[0-9]+_host_[a-z_]+\(.*\) \{$/ {
    line = $0
    sub(/^m_u64 f_[0-9]+_/, "", line)
    hook = substr(line, 1, index(line, "(") - 1)
    if (!(hook in expected) || seen[hook]++) fail("unexpected binding " hook)
    args = substr(line, index(line, "(") + 1)
    sub(/\) \{$/, "", args)
    n = args == "void" ? 0 : split(args, part, ", ")
    call = ""
    for (i = 1; i <= n; i++) {
        if (split(part[i], word, " ") != 2) fail("unexpected parameter in " hook)
        if (word[1] == "m_mut" || word[1] == "m_words" || word[1] == "m_slice")
            value = word[2] ".data, " word[2] ".len"
        else if ((word[1] == "m_vec" || word[1] == "m_slots") && sub(/^\*/, "", word[2]))
            value = word[2] "->data, " word[2] "->len"
        else if (word[1] == "m_u64" || word[1] == "m_u8") value = word[2]
        else fail("unexpected type in " hook)
        call = call (i > 1 ? ", " : "") value
    }
    print
    print "    return " hook "(" call ");"
    skipping = 1
    skipped = 0
    unbound = 0
    next
}
skipping && /^\}$/ {
    if (!unbound) fail("binding without its stop")
    skipping = 0
    bound++
    print
    next
}
# The unbound body is one false assertion and a zero result.
skipping {
    skipped++
    if (skipped == 1 && $0 !~ /^m_bool t[0-9_]+ = 0;$/) fail("unexpected body")
    if (skipped == 2 && $0 ~ /^check\(t[0-9_]+\);$/) unbound = 1
    if (skipped > 4) fail("unexpected body")
    next
}
{ print }
END { if (!failed && (skipping || bound != total)) fail("incomplete bindings") }
function fail(why) {
    print "reconciliation driver: " why > "/dev/stderr"
    failed = 1
    exit 1
}
