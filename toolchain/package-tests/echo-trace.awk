# The rule for one connection of the echo server (kotowari/09 section 4, "Echo
# history"), apart from the server, its counters and its framer. Input:
#   trace NAME                  a new connection
#   rounds NUMBER               it has read this often before
#   + receive BYTE ...          what a read returned
#   + sent BYTE ...             what a write accepted, in pieces of any size
#   + close REASON              end, read-error, write-stopped, line-too-long
#                               or round-limit
# An event with + has to be allowed. One with - has to be refused, for the
# reason after a second -, and changes nothing.
BEGIN { BUFFER = 4096; ROUNDS = 1000000 }
function judge(kind,    i, last, whole) {
    # last is the place of the last line feed that waits.
    last = 0
    for (i = 1; i <= waiting; i++) if (byte[first + i] == 10) last = i
    whole = last > 0
    if (closed) return "after the end"
    if (kind == "receive") {
        if (whole) return "a read before all whole lines are sent"
        if (rounds >= ROUNDS || !count || count > BUFFER - waiting) return "a read beyond the limits"
        rounds++
        for (i = 1; i <= count; i++) byte[first + ++waiting] = given[i]
        return ""
    }
    if (kind == "sent") {
        if (!count || count > last) return "not the next bytes of whole lines"
        for (i = 1; i <= count; i++) if (byte[first + i] != given[i]) return "not the next bytes of whole lines"
        first += count; waiting -= count
        return ""
    }
    if (kind != "close") return "no event"
    # Only a write that stops leaves a whole line behind.
    if (given[1] == "write-stopped") i = whole
    else if (given[1] == "line-too-long") i = !whole && waiting == BUFFER
    else if (given[1] == "round-limit") i = !whole && waiting < BUFFER && rounds == ROUNDS
    else if (given[1] == "end" || given[1] == "read-error") i = !whole && waiting < BUFFER && rounds < ROUNDS
    else return "no event"
    if (!i) return "another reason than what waits says"
    closed = 1
    return ""
}
$1 == "trace" { name = $2; first = waiting = rounds = closed = 0; traces++; next }
$1 == "rounds" { rounds = $2; next }
{
    count = 0; want = ""
    for (i = 3; i <= NF && $i != "-"; i++) given[++count] = $i
    for (i++; i <= NF; i++) want = want (want == "" ? "" : " ") $i
    found = judge($2)
    events++
    if (($1 != "+" && $1 != "-") || ($1 == "+") != (found == "") || found != want) {
        print name ", event " events " (" $2 "): " (found == "" ? "allowed" : found) > "/dev/stderr"; bad = 1 }
}
END { if (bad || !events) exit 1; print traces " traces with " events " events" }
