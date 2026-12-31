# Print the steps in an index as one text. The work directory becomes /W and
# the home directory /H. Digests that depend on the toolchain get the name of
# what they identify, and a number when there are several. So do those of
# linked programs, their certificates and the recipe, and the sizes of
# programs are left out. The help is one line, whose text cli.sh compares.
# Measured tools of the host are left out.
function name(digest, kind) {
    if (digest in known) return
    if (kind != "build") { count[kind]++; known[digest] = "sha256:" kind count[kind] }
    else known[digest] = "sha256:build"
    if (kind == "certificate") generation[substr(digest, 8)] = kind count[kind]
}
function learn(s, before, kind) {
    while ((at = index(s, before "sha256:")) > 0) {
        s = substr(s, at + length(before))
        if (substr(s, 1, 71) ~ /^sha256:[0-9a-f]+$/) name(substr(s, 1, 71), kind)
        s = substr(s, 8)
    }
}
function change(s, from, to,    out, at) {
    out = ""
    while ((at = index(s, from)) > 0) { out = out substr(s, 1, at - 1) to; s = substr(s, at + length(from)) }
    return out s
}
function clean(s,    out, at) {
    s = change(change(s, work, "/W"), home, "/H")
    for (at in generation) s = change(s, "releases/" at, "releases/" generation[at])
    out = ""
    while ((at = index(s, "sha256:")) > 0) {
        out = out substr(s, 1, at - 1)
        s = substr(s, at)
        if (substr(s, 1, 71) in known) { out = out known[substr(s, 1, 71)]; s = substr(s, 72) }
        else { out = out "sha256:"; s = substr(s, 8) }
    }
    return out s
}
function each(file, learning, prefix,    line, part) {
    while ((getline line < file) > 0) {
        if (learning) {
            learn(line, "(stage S0, build ", "build")
            learn(line, "\"build\":\"", "build")
            learn(line, "\"toolchain\":\"", "build")
            learn(line, "\"plan_digest\":\"", "plan")
            learn(line, "Plan digest  ", "plan")
            learn(line, "\"approval_digest\":\"", "approval")
            # The kernel of a native profile is a part of the toolchain.
            if (line ~ /makoto-linear\/[0-9] replay base /) learn(line, " replay base ", "base")
            if (line ~ / (linked|built|published release) /) {
                learn(line, " bytes, ", "program")
                learn(line, "/1 (", "recipe")
                if (line ~ / published /) learn(line, " (", "program")
            }
            # The lock names the toolchain, so its digest is that of a tool too.
            if (match(line, /"input":"Kamotsu.lock","new":(null|"[^"]*"),"old":(null|"[^"]*")/)) {
                part = substr(line, RSTART, RLENGTH)
                learn(part, "\"old\":\"", "lock")
                learn(part, "\"new\":\"", "lock")
            }
            if (line ~ /^ +Kamotsu.lock  /) { learn(line, "Kamotsu.lock  ", "lock"); learn(line, " → ", "lock") }
            # So does a compatibility certificate. A proposal names those that it relies
            # on, and the directory of a package that it cannot freeze.
            if (line ~ /"kind":"compat"/ || line ~ /"compatibility":\[/) {
                learn(line, "\"certificate\":\"", "compatibility")
                if (line ~ /"certificate":"|"reason":"cannot freeze /) learn(line, "\"proposal_digest\":\"", "proposal")
            }
            if (line ~ / by certificate sha256:/) { learn(line, " by certificate ", "compatibility"); bound = 1 }
            if (line ~ /  unchecked: cannot freeze /) bound = 1
            if (line ~ /^ +Proposal sha256:/) { if (bound) learn(line, "Proposal ", "proposal"); bound = 0 }
            learn(line, ".ofuda (", "certificate")
            learn(line, ".ofuda strictly (", "certificate")
            learn(line, "\"artifact\":\"", "program")
            learn(line, "\"ofuda\":\"", "certificate")
            if (line ~ /^Makoto /) { listing = 0; learn(line, "  ", "build") }
            if (listing) learn(line, "  ", "approval")
            if (line == "Approval digests (--expect-plan)") listing = 1
        } else {
            if (line ~ /^kamotsu — the Makoto build tool/ || line ~ /^makotoc — the Makoto compiler driver/) { print prefix "(the help)"; break }
            # The words after this are those of the installed git.
            sub(/git failed: [^"]*/, "git failed: (message)", line)
            # Systems number this error differently.
            sub(/Too many levels of symbolic links \(os error [0-9]+\)/, "Too many levels of symbolic links", line)
            # The name of a bounds run depends on the toolchain.
            gsub(/bounds\/v1\/[0-9a-f]+/, "bounds/v1/RUN", line)
            sub(/run [0-9a-f]+ for /, "run RUN for ", line)
            sub(/"run":"[0-9a-f]+"/, "\"run\":\"RUN\"", line)
            # The recipe, the target and the tools of this host.
            sub(/linked .* \([0-9]+ bytes, /, "&#", line)
            sub(/[0-9]+ bytes, #/, "N bytes, ", line)
            sub(/built [0-9]+ bytes under/, "built N bytes under", line)
            gsub(/cc-[a-z0-9_]+-[a-z0-9_]+\//, "cc-HOST/", line)
            sub(/"target":"[a-z0-9_]+-[^"]*"/, "\"target\":\"HOST\"", line)
            sub(/"native_tools":\{"compiler".*,"status":"resolved"\},"operation"/, "\"native_tools\":{\"status\":\"resolved\"},\"operation\"", line)
            if (tools && line ~ /^  /) continue
            tools = 0
            if (sub(/ for [^ ]*  sha256:[0-9a-f]+$/, " for HOST (compiler, linker, SDK and inspector identities)", line)) tools = 1
            sub(/ for [^ ]* \(compiler/, " for HOST (compiler", line)
            print prefix clean(line)
        }
    }
    close(file)
}
{ step[NR] = $0 }
END {
    for (n = 1; n <= NR; n++) {
        split(step[n], f, " ")
        if (f[1] == "run" || f[1] == "show") each(logs f[2] ".out", 1, "")
        if (f[1] == "run") each(logs f[2] ".err", 1, "")
    }
    for (n = 1; n <= NR; n++) {
        split(step[n], f, " ")
        rest = step[n]
        sub(/^[a-z]+ /, "", rest)
        if (f[1] == "note") { print "# " clean(rest); continue }
        sub(/^[0-9]+ /, "", rest)
        if (f[1] == "show" || f[1] == "tree") { print "# " f[1] " " clean(rest); each(logs f[2] ".out", 0, "  "); continue }
        sub(/^[0-9]+ /, "", rest)
        print "$ " clean(rest)
        each(logs f[2] ".out", 0, "  ")
        each(logs f[2] ".err", 0, "! ")
        if (f[3] != 0) print "[" f[3] "]"
    }
}
