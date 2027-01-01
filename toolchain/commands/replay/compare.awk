# Compare the transcript of a part, command by command, with the recorded one.
#   awk -v part=NAME -f compare.awk known.txt EXPECTED GOT
# The commands of the part in known.txt must differ and all others must agree.
# A line of the kind `stages` is an audit that stops because the program has no
# stages. Either all of these stop or all of them agree.
function report(text) { print "  " part " " text > "/dev/stderr"; failed = 1 }
function show(sign, text,   lines, count, i) {
    count = split(text, lines, "\n")
    for (i = 1; i < count; i++) print "    " sign " " lines[i] > "/dev/stderr"
}
function differ(i) { show("-", old[i]); show("+", new[i]) }
FNR == 1 { file++ }
file == 1 {
    if ($0 !~ /^#/ && $1 == part) {
        number = $2 + 0
        if (number in kind) report("known.txt names command " number " twice")
        kind[number] = $3
        text = $0
        sub(/^[^ ]+ +[0-9]+ +[^ ]+ /, "", text)
        name[number] = text
    }
    next
}
file == 2 { if (/^\$ /) { olds++; oldname[olds] = $0 } old[olds + 0] = old[olds + 0] $0 "\n"; next }
{ if (/^\$ /) { news++; newname[news] = $0 } new[news + 0] = new[news + 0] $0 "\n" }
END {
    if (file != 3 || !olds || !news) { report("has an empty transcript"); exit 1 }
    if (olds != news) report("has " news " commands and " olds " are recorded")
    if (old[0] != new[0]) report("differs before the first command")
    for (i = 1; i <= olds && i <= news; i++) {
        if (oldname[i] != newname[i]) { report(i " is another command: " newname[i] " and not " oldname[i]); break }
        same = old[i] == new[i]
        if (!(i in kind)) {
            if (!same) { report(i " differs: " oldname[i]); differ(i) }
            continue
        }
        if (name[i] != oldname[i]) report("known.txt has another command for " i ": " name[i])
        listed++
        if (kind[i] == "stages") {
            stop = index(new[i], "\n! (the stages are missing)\n") > 0
            if (stop) { stopped++; known++ } else if (same) full++
            else { report(i " differs: " oldname[i]); differ(i) }
        } else if (same) report(i " now agrees, so it must leave known.txt: " oldname[i])
        else known++
    }
    if (stopped && full) report("stops at missing stages in " stopped " audits and not in " full)
    for (i in kind) total++
    if (total != listed) report("has " listed + 0 " of the " total " commands in known.txt")
    if (failed) exit 1
    print "replay " part ": " news " commands, " known + 0 " with a known difference"
}
