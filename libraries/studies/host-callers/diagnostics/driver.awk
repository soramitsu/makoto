# Select the linked modules that some drivers reach, add the drivers and
# print one framed compiler input. driver.sh sets here, tree, drivers and
# examples, the file that receives the number of selected examples, and
# direct, the file that receives every example which an accessor file names
# in a comment and evaluates by calls instead.
function stop(why) { print "driver.sh: " why > "/dev/stderr"; bad = 1; exit 1 }

# Drop comments and the text of literals, where a path is only prose.
function plain(row,    code, i, n, c, quoted) {
    if (!index(row, "//") && !index(row, "\"")) return row
    code = ""; quoted = 0; n = length(row)
    for (i = 1; i <= n; i++) {
        c = substr(row, i, 1)
        if (quoted) {
            if (c == "\\") i++
            else if (c == "\"") quoted = 0
        } else if (c == "\047" && substr(row, i, 3) == "\047\"\047") i += 2
        else if (c == "\"") quoted = 1
        else if (c == "/" && substr(row, i, 2) == "//") break
        else code = code c
    }
    return code
}

# Record every module that a row names before two colons.
function reach(from, row,    word) {
    if (!index(row, "::")) return
    row = plain(row)
    while (match(row, /[a-zA-Z_][a-zA-Z_0-9]*::/)) {
        word = substr(row, RSTART, RLENGTH - 2)
        if (word != from && !((from, word) in edge)) { edge[from, word] = 1; next_edge[from] = next_edge[from] " " word }
        row = substr(row, RSTART + RLENGTH)
    }
}

function visit(name,    list, n, i) {
    if (name in kept) return
    kept[name] = 1
    n = split(next_edge[name], list, " ")
    for (i = 1; i <= n; i++) if (list[i] in module) visit(list[i])
}

# Read a file and record what it reaches. Return whether it exists. Lines
# from "// With MODULE" or "// Without MODULE" to "// End" depend on whether
# the export links that module, because the client and the peer differ.
function load(path, from,    row, status, text, on, word) {
    text = ""; on = 1
    while ((status = (getline row < path)) > 0) {
        if (row ~ /^ *\/\/ With(out)? [a-z0-9_]+$/) {
            split(row, word, " ")
            on = (word[3] in module) == (word[2] == "With")
        } else if (row ~ /^ *\/\/ End$/) on = 1
        else if (on) { text = text row "\n"; reach(from, row) }
    }
    close(path)
    loaded = text
    return status == 0
}

# An accessor file can name a clause of a contract that the checked compiler
# does not accept, as "// Clause N TEXT", and an equivalent one that it does
# accept, as "// Becomes TEXT" on the next line. The text has to occur exactly N
# times in the module when its turn comes. Nothing else changes.
function restate(name, text,    row, n, i, j, times, old, new, at, seen, left, done) {
    n = split(text, row, "\n")
    for (i = 1; i <= n; i++) {
        if (row[i] !~ /^\/\/ (Clause|Becomes) /) continue
        if (row[i] !~ /^\/\/ Clause [1-9][0-9]* ./ || row[i + 1] !~ /^\/\/ Becomes ./) stop("access/" name ".mkt has half a clause")
        old = substr(row[i], 11)
        times = old + 0
        old = substr(old, index(old, " ") + 1)
        new = substr(row[i + 1], 12)
        seen = 0
        for (j = 1; j <= parts; j++) {
            if (part_name[j] != name) continue
            left = body[j]
            done = ""
            while (at = index(left, old)) {
                done = done substr(left, 1, at - 1) new
                left = substr(left, at + length(old))
                seen++
            }
            body[j] = done left
        }
        if (seen != times) stop("the text " old " occurs " seen " times in " name)
        i++
    }
}

/^#(file|spec|proof) [a-zA-Z_0-9]+$/ {
    if ($1 == "#file") { module[$2] = 1; order[++count] = $2 }
    now = $2; kind = $1; part_name[++parts] = $2; part_kind[parts] = $1
    next
}
parts {
    body[parts] = body[parts] $0 "\n"
    reach(now, $0)
    if ($0 == "#[test]") tests[now]++
    if ($0 ~ /^example /) samples[now]++
}

END {
    if (bad) exit 1
    total = split(drivers, name, " ")
    for (i = 1; i <= total; i++) {
        if (!load(here "/" name[i] ".mkt", "")) stop("cannot read " name[i] ".mkt")
        text[i] = loaded
        # The first line lists the modules whose original tests and examples
        # belong to the comparison. A question mark permits a missing module.
        head = substr(loaded, 1, index(loaded, "\n") - 1)
        if (head !~ /^\/\/ Modules: [a-z0-9_? ]+$/) stop(name[i] ".mkt does not list its modules")
        n = split(substr(head, 13), own, " ")
        for (j = 1; j <= n; j++) {
            if (sub(/\?$/, "", own[j]) && !(own[j] in module)) continue
            if (!(own[j] in module)) stop("the export has no module " own[j])
            next_edge[""] = next_edge[""] " " own[j]
            own_tests[i] += tests[own[j]]
            own_samples[i] += samples[own[j]]
        }
    }
    # An accessor can reach a module that the original does not name.
    for (i = 1; i <= count; i++) if (load(here "/access/" order[i] ".mkt", order[i])) access[order[i]] = loaded
    visit("")
    for (i = 1; i <= count; i++) if (order[i] in kept && order[i] in access) restate(order[i], access[order[i]])

    for (i = 1; i <= count; i++) if (order[i] in kept) { print "mod " order[i] ";"; every += samples[order[i]] }
    print "mod trial_source;\nmod trial;"
    for (i = 1; i <= total; i++) print "mod trial_" name[i] ";"
    print "fn main() -> u8 uses env, io, alloc {"
    print "    let mut name: [u8; 128] = [0; 128];"
    print "    let n: usize = trial::begin(&mut name);"
    print "    if n > 128 { return (n - 129) as u8; }"
    for (i = 1; i <= total; i++) {
        print "    if trial::same(&name[0..n], b\"" name[i] "\") {"
        print "        trial::original(" own_tests[i] + 0 ", " own_samples[i] + 0 ");"
        print "        trial_" name[i] "::run();\n        return 0;\n    }"
    }
    print "    print_str(\"The program does not hold this driver\\n\");\n    return 2;\n}"
    for (i = 1; i <= parts; i++) {
        if (part_kind[i] != "#file") break
        if (!(part_name[i] in kept)) continue
        printf "\n#file %s\n%s", part_name[i], body[i]
        if (!(part_name[i] in access)) continue
        printf "%s", access[part_name[i]]
        n = split(access[part_name[i]], own, "\n")
        for (j = 1; j <= n; j++) if (own[j] ~ /^\/\/ example /) print part_name[i] " " substr(own[j], 4) > direct
    }
    print "\n#file trial_source"
    print "pub fn tree(text: &[u8]) -> bool { return text == b\"" tree "\"; }"
    if (!load(here "/trial.mkt", "")) stop("cannot read trial.mkt")
    printf "\n#file trial\n%s", loaded
    for (j = 1; j <= total; j++) printf "\n#file trial_%s\n%s", name[j], text[j]
    for (; i <= parts; i++) {
        if (part_kind[i] == "#file") stop("unexpected section order")
        if (part_name[i] in kept) printf "\n%s %s\n%s", part_kind[i], part_name[i], body[i]
    }
    if (!load(here "/trial.spec.mkt", "")) stop("cannot read trial.spec.mkt")
    printf "\n#spec trial\n%s", loaded
    print every + 0 > examples
    printf "" > direct
}
