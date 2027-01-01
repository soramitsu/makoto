# Unpack one file of recorded runs.
#   awk -v to=DIRECTORY -f recorded.awk recorded/NAME.txt
# A case becomes DIRECTORY/CASE with the package in pkg and the runs in
# .runs/NN: the arguments one in a line, the status, where the run starts,
# what it prints, and the files that it writes with their modes. A file
# named dispatcher marks a run that is answered before the exact path starts.
# A line that starts with a bar ends with a newline, one with > does not.
function start(path) { if (file != "") close(file); file = path; printf "" > file }
function folder(path) { if (!(path in made)) { made[path] = 1; gsub(/'/, "'\\''", path); system("mkdir -p '" path "'") } }
function parent(path) { sub(/\/[^\/]*$/, "", path); return path }
/^\|/ { print substr($0, 2) > file; next }
/^>/ { printf "%s", substr($0, 2) > file; next }
/^case: / { at = to "/" substr($0, 7); runs = 0; folder(at "/pkg"); folder(at "/.runs"); print substr($0, 7) > (to "/cases"); next }
/^file: / { path = at "/" substr($0, 7); folder(parent(path)); start(path); next }
/^run: / {
    run = sprintf("%s/.runs/%02d", at, runs++)
    folder(run "/want")
    print $2 > (run "/status"); close(run "/status")
    print $3 > (run "/start"); close(run "/start")
    start(run "/stdout"); start(run "/stderr"); start(run "/modes"); start(run "/arguments")
    next
}
/^arg: / { print substr($0, 6) > (run "/arguments"); file = run "/arguments"; next }
/^dispatcher:$/ { printf "" > (run "/dispatcher"); close(run "/dispatcher"); next }
/^stdout:$/ { start(run "/stdout"); next }
/^stderr:$/ { start(run "/stderr"); next }
/^tree: / { print substr($0, 7) > (run "/tree"); close(run "/tree"); next }
/^mode: / { print substr($0, 7) > (run "/modes"); file = run "/modes"; next }
/^want: / { path = run "/want/" substr($0, 7); folder(parent(path)); start(path); next }
{ print "recorded.awk: unknown line " FNR ": " $0 | "cat >&2"; bad = 1; exit 1 }
END { if (bad) exit 1 }
