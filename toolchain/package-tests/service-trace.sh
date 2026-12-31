# What the echo server may never do with a connection: leave out a line, send
# one twice or in another order, send what is no whole line yet, or stop for
# another reason than there is. echo-trace.awk has the rule. service-frame.sh
# gives it the lines of the framer, and service-packages-echo.sh the server a
# client. No tool takes part here.
. "$here/lib.sh"
# The limits of the rule are those of the server.
must grep -q '^const BUF: usize = 4096;$' "$root/examples/0.2/echo/src/main.mkt"
must grep -q '^const MAX_ROUNDS: u64 = 1000000;$' "$root/examples/0.2/echo/src/main.mkt"
# Texts as numbers of bytes. A letter is 97 and up, and / is a line feed.
bytes() {
    awk '{ n = split($0, word, " "); out = ""
        for (i = 1; i <= n; i++) {
            if (i > 2 && word[1] ~ /^[-+]$/ && word[2] ~ /^(receive|sent)$/ && word[i] != "-" && !tail) {
                for (j = 1; j <= length(word[i]); j++) { c = substr(word[i], j, 1)
                    out = out " " (c == "/" ? 10 : index("abcdefghijklmnopqrstuvwxyzX", c) + 96) }
            } else { if (word[i] == "-" && i > 1) tail = 1; out = out (i > 1 ? " " : "") word[i] }
        }
        tail = 0; print out }'
}
whole='not the next bytes of whole lines'
left='another reason than what waits says'
judged() { note "$1"; bytes > events; must awk -f "$here/echo-trace.awk" events > said; note "$(cat said)"; }
judged 'Missing, twice, in another order, before its end, and another byte' << END
trace missing
+ receive one/two/tail
+ sent one/
- close end - $left
trace twice
+ receive one/two/tail
- sent one/one/ - $whole
trace order
+ receive one/two/tail
- sent two/one/ - $whole
trace unfinished
+ receive one/two/tail
- sent one/two/t - $whole
trace byte
+ receive one/two/tail
- sent one/tXo/ - $whole
trace early
+ receive one
- sent o - $whole
+ receive /two/
+ sent one/two/
+ close end
END
judged 'A write that stops leaves exactly the rest, and no other end leaves a line' << END
trace stopped
+ receive one/two/
+ sent on
- sent on - $whole
- receive again - a read before all whole lines are sent
+ close write-stopped
trace end
+ receive one/
+ sent on
- close end - $left
- close read-error - $left
- close round-limit - $left
- close line-too-long - $left
trace partial
+ receive partial
+ close read-error
trace nothing
- close write-stopped - $left
END
full=$(awk 'BEGIN { for (i = 0; i < 4096; i++) printf "a" }')
judged 'The server itself ends a connection for a line without end or after the last round' << END
trace long
+ receive $full
- receive / - a read beyond the limits
+ close line-too-long
trace rounds
rounds 999999
+ receive last/
+ sent last/
- receive x - a read beyond the limits
+ close round-limit
END
