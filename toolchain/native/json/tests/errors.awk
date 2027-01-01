# Judge the output of errors.mkt for one kind of error. A line
# "package NAME DIGEST" precedes that of each package.
function judge() {
    if (place == "") return
    if (place == 0) {
        # The copy without an error shows that a difference is the error's.
        if (digest != wanted || wanted == "" || !sound) print "FAIL " name " without error " kind " differs"
    } else {
        total++
        if (stopped) stops++
        else if (digest == "") refusals++
        else if (digest != wanted) digests++
        else if (!sound) checker++
        else print "FAIL error " kind " in " name " was not noticed at place " place
    }
    place = ""
}
/^FAIL / { print; next }
/^package / { judge(); name = $2; wanted = $3; next }
/^place / { judge(); place = $2; digest = ""; sound = 0; stopped = 0; next }
/^sound$/ { sound = 1; next }
/^stopped$/ { stopped = 1; next }
/^Core sha256:/ { digest = substr($0, 13) }
END {
    judge()
    if (!digests) print "FAIL error " kind " never reached a comparison"
    printf "error %s: %d places, %d other digests, %d refusals, %d stops, %d only by the checker of Core\n", kind, total, digests, refusals, stops, checker
}
