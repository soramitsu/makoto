# The framer of the echo server, for each buffer that a server has when its
# input comes in two reads, cut at every place, and each complete line is
# taken from the front. The lengths are those of a search in awk. The full
# buffer of 4096 bytes is the limit. Then the lines that the framer gives, sent
# in pieces of two bytes, follow the rule of echo-trace.awk for each cut.
# service-trace.sh has what the rule refuses, service-packages-echo.sh the server.
. "$here/lib.sh"
language=0.2.0 profile=makoto-linear/4
package frames frames -
printf '[capabilities]\nio = true\n' >> frames/Kamotsu.toml
cp "$root"/examples/0.2/net/src/lines.mkt "$root"/examples/0.2/net/src/lines.spec.mkt frames/src/
# The input: one LF LF NUL 255 CR LF unfinished.
awk -v expected="$work/expected" '
    BEGIN {
        n = split("111 110 101 10 10 0 255 13 10 117 110 102 105 110 105 115 104 101 100", x, " ")
        print "mod lines;\n\nuse lines::frame;\n\nfn main() -> u8 uses io {"
        printf "    let input: [u8; %d] = [", n
        for (i = 1; i <= n; i++) printf "%s%du8", (i > 1 ? ", " : ""), x[i]
        print "];"
        for (cut = 1; cut < n; cut++) {
            start = 0
            for (part = 0; part < 2; part++) {
                end = part ? n : cut
                while (start < end) {
                    k = 0
                    for (i = start + 1; i <= end && !k; i++) if (x[i] == 10) k = i - start
                    if (!((start, end) in seen)) {
                        seen[start, end] = 1
                        printf "    print_str(\"%d %d \");\n    print_uint(frame(&input[%d..%d], 4096) as u64);\n    println();\n", start, end, start, end
                        print start, end, k > expected
                    }
                    if (!k) break
                    start += k
                }
            }
        }
        print "    let mut line: [u8; 4096] = [97u8; 4096];"
        print "    print_uint(frame(&line, 4096) as u64);\n    println();\n    line[4095] = 10;"
        print "    print_uint(frame(&line, 4096) as u64);\n    println();\n    0\n}"
        print "18446744073709551615\n4096" > expected
    }' > frames/src/main.mkt
json --package frames run
must test "$status" = 0
must cmp "$log/$step.out" expected
cp "$log/$step.out" printed
must grep -q '"exit_status":0,"kind":"run".*"unknown_checks":0' "$log/$step.err"
brief_err
note 'each length is that of the search'
# The traces are made of the lengths that the program printed.
awk '
    BEGIN { n = split("111 110 101 10 10 0 255 13 10 117 110 102 105 110 105 115 104 101 100", x, " ") }
    NF == 3 { length_[$1, $2] = $3 }
    END {
        for (cut = 1; cut < n; cut++) {
            print "trace " cut
            start = 0
            for (part = 0; part < 2; part++) {
                end = part ? n : cut
                printf "+ receive"
                for (i = part ? cut + 1 : 1; i <= end; i++) printf " %d", x[i]
                print ""
                while (start < end) {
                    if (!((start, end) in length_)) { print "no length for " start " to " end; exit }
                    k = length_[start, end]
                    if (!k) break
                    for (i = 1; i <= k; i++) printf("%s%s%s", (i % 2 ? "+ sent " : " "), x[start + i], (i % 2 && i < k ? "" : "\n"))
                    start += k
                }
            }
            print "+ close end"
        }
    }' printed > events
must awk -f "$here/echo-trace.awk" events > said
note "$(cat said) follow the rule"
