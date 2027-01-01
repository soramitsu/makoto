# Unpack one file of recorded runs.
#   awk -v dir=DIRECTORY -f recorded.awk FILE
# The files go to DIRECTORY/N, and DIRECTORY/plan says what to do with them:
#   put N PATH    PATH has these bytes before the next run
#   clear         start with no files
#   drop PATH     there is no PATH
#   empty PATH    an empty directory
#   run N         N.in is the working directory, N.args has one argument on each
#                 line, N.status, N.out and N.err are the answer
#   keep N PATH   the run wrote PATH with these bytes
#   keep =OLD PATH    or with those of the file OLD
#   none          the run wrote nothing else
# In the recording a line with | is a whole line of the last named file, and a
# line with > ends without a newline.
function start(name) { if (out != "") close(out); out = dir "/" name; printf "" > out }
function fresh() { n++; start(n); return n }
/^\|/ { print substr($0,2) >> out; next }
/^>/ { printf "%s", substr($0,2) >> out; next }
/^;/ || /^$/ { next }
{ at = index($0," "); key = at ? substr($0,1,at-1) : $0; rest = at ? substr($0,at+1) : "" }
key == "put" || key == "keep" { print key, fresh(), rest > (dir "/plan"); next }
# The bytes of a file that was there before.
key == "same" { at = index(rest," "); print "keep", "=" substr(rest,1,at-1), substr(rest,at+1) > (dir "/plan"); next }
key == "drop" || key == "empty" || key == "none" || key == "clear" { print key (rest == "" ? "" : " " rest) > (dir "/plan"); next }
key == "run" { r++; print rest > (dir "/" r ".in"); close(dir "/" r ".in"); printf "" > (dir "/" r ".args"); args = dir "/" r ".args"; print "run", r > (dir "/plan"); next }
key == "arg" { print rest > args; next }
key == "exit" { close(args); print rest > (dir "/" r ".status"); close(dir "/" r ".status"); start(r ".out"); close(out); start(r ".err"); close(out); next }
key == "out" || key == "err" { start(r "." key); next }
{ print "recorded.awk: line " NR ": " $0 > "/dev/stderr"; failed = 1; exit 1 }
