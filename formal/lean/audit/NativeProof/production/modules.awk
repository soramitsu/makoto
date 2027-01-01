# Print the modules that one program links, dependencies first.
#   awk -v root=ROOT -v main=FILE [-v replaced="NAME=PATH ..."] -f modules.awk LIST
# LIST names the candidate sources, one path below ROOT on each line. The
# output has a line "std NAME" for each standard module and a line
# "module PATH" without the extension for each production module. A name in
# `replaced` is read from the given path (also without its extension), whether
# LIST has it or not.
function code(line,    out, i, n, c, quoted) {
    # Names in string literals and comments are not references.
    if (line !~ /["\/]/) return line
    out = ""; quoted = 0; n = length(line)
    for (i = 1; i <= n; i++) {
        c = substr(line, i, 1)
        if (quoted) {
            if (c == "\\") i++
            else if (c == "\"") quoted = 0
            continue
        }
        if (substr(line, i, 3) == "'\"'") { i += 2; continue }
        if (c == "\"") { quoted = 1; continue }
        if (substr(line, i, 2) == "//") break
        out = out c
    }
    return out
}
function scan(file, own,    line, rest, name, status) {
    while ((status = (getline line < file)) > 0) {
        rest = code(line)
        while (match(rest, /[A-Za-z_][A-Za-z_0-9]*::/)) {
            name = substr(rest, RSTART, RLENGTH - 2)
            rest = substr(rest, RSTART + RLENGTH)
            if (name == "std") {
                match(rest, /^[a-z_0-9]+(::)?/)
                name = substr(rest, 1, RLENGTH)
                rest = substr(rest, RLENGTH + 1)
                sub(/::$/, "", name)
                list[own] = list[own] " std:" name
            } else if (name in where) list[own] = list[own] " " name
        }
    }
    close(file)
    return status == 0
}
function visit(key, path,    parts, n, i, dep) {
    if (key in state) return
    state[key] = 1
    list[key] = ""
    if (!scan(path ".mkt", key)) { print "modules.awk: cannot read " path ".mkt" > "/dev/stderr"; failed = 1; return }
    scan(path ".spec.mkt", key)
    scan(path ".proof.mkt", key)
    n = split(list[key], parts, " ")
    for (i = 1; i <= n; i++) {
        dep = parts[i]
        if (dep in state) continue
        if (dep ~ /^std:/) visit(dep, root "/std/" substr(dep, 5))
        else visit(dep, where[dep])
    }
    if (key ~ /^std:/) print "std " substr(key, 5)
    else if (key != "main program") print "module " path
}
BEGIN {
    n = split(replaced, pairs, " ")
    for (i = 1; i <= n; i++) {
        cut = index(pairs[i], "=")
        fixed[substr(pairs[i], 1, cut - 1)] = substr(pairs[i], cut + 1)
    }
}
{
    name = $0
    sub(/^.*\//, "", name)
    sub(/\.mkt$/, "", name)
    if (name == "main" || name == "cases" || name ~ /\./) next
    path = root "/" $0
    sub(/\.mkt$/, "", path)
    if (name in where) { twice[name] = 1; next }
    where[name] = path
}
END {
    # A name that is not in LIST adds a module. One without a use is refused
    # below, so a misspelled replacement cannot leave the original in place.
    for (name in fixed) where[name] = fixed[name]
    entry = main
    sub(/\.mkt$/, "", entry)
    visit("main program", entry)
    for (name in state) if (name in twice) { print "modules.awk: two modules named " name > "/dev/stderr"; failed = 1 }
    for (name in fixed) if (!(name in state)) { print "modules.awk: the program does not use " name > "/dev/stderr"; failed = 1 }
    exit failed
}
