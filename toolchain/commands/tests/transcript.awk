# Print the steps in an index as one text. The work directory becomes /W and
# the home directory /H. Digests that depend on the toolchain get the name of
# what they identify, and a number when there are several. So do those of
# linked programs, their certificates and the recipe, and the sizes of
# programs are left out. The help is one line, whose text cli.sh compares.
# Measured tools of the host are left out.
#
# `build` is the build that the program gives with --version. Only this digest
# becomes sha256:build, so that a record of another program shows its own.
# Without it every build in the output gets the name.
BEGIN { if (build != "") known[build] = "sha256:build" }
function name(digest, kind) {
    if (digest in known) return
    if (kind != "build") { count[kind]++; known[digest] = "sha256:" kind count[kind] }
    else known[digest] = "sha256:build"
    if (kind == "certificate") {
        generation[substr(digest, 8)] = kind count[kind]
        number[substr(digest, 8)] = count[kind]
    }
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
# A Windows pointer selects a generation in place of the release link. Use
# its exact file operands only for this build and the following verifications.
# Keep the generation itself, the digests and all diagnostics as they were.
function release_path(s, role,    shown, dir) {
    if (files[4] == "") return s
    shown = "target/release/" files[4]
    if (role == "show" && s == files[3]) return shown ".ofuda"
    if (role == "run" && s ~ /^(--message-format json )?verify /) {
        s = change(" " s " ", " " files[3] " ", " " shown ".ofuda ")
        s = change(s, " " files[2] " ", " " shown " ")
        return substr(s, 2, length(s) - 2)
    }
    if (role != "status" || f[1] != "run") return s
    dir = files[5] "/"
    if (s ~ /^( +Ofuda  |\{"component":"Ofuda","kind":"status","message":")wrote /)
        return change(s, "wrote " dir files[3] " (", "wrote " dir shown ".ofuda (")
    if (s ~ /^( +Ofuda  |\{"component":"Ofuda","kind":"status","message":")decoded /)
        return change(s, "decoded " files[3] " strictly (", "decoded " shown ".ofuda strictly (")
    if (s ~ /^( +Kamotsu  |\{"component":"Kamotsu","kind":"status","message":")published release /)
        return change(s, "published release " dir files[2] " (", "published release " dir shown " (")
    return s
}
function clean(s,    out, at) {
    if (paths[2] != "" && paths[3] != "") s = change(change(s, paths[2], "/W"), paths[3], "/H")
    s = change(change(s, work, "/W"), home, "/H")
    for (at in generation) s = change(s, "releases/" at, "releases/" generation[at])
    # A replay base for Lean also has the digest of the code that made it in its name.
    if (match(s, /base\/audited-[0-9a-f]+-/) && RLENGTH == 78) s = substr(s, 1, RSTART + 12) "BUILDER" substr(s, RSTART + RLENGTH - 1)
    if (match(s, /evidence file `[0-9a-f]+`/) && ("sha256:" substr(s, RSTART + 15, RLENGTH - 16)) in known)
        s = substr(s, 1, RSTART + 14) substr(known["sha256:" substr(s, RSTART + 15, RLENGTH - 16)], 8) substr(s, RSTART + RLENGTH - 1)
    out = ""
    while ((at = index(s, "sha256:")) > 0) {
        out = out substr(s, 1, at - 1)
        s = substr(s, at)
        if (substr(s, 1, 71) in known) { out = out known[substr(s, 1, 71)]; s = substr(s, 72) }
        else { out = out "sha256:"; s = substr(s, 8) }
    }
    return out s
}
# The name of a bounds run depends on the toolchain. An evidence object names
# its base, and the file has its digest.
function place(line) {
    gsub(/bounds\/v1\/[0-9a-f]+/, "bounds/v1/RUN", line)
    sub(/\.evidence\/[0-9a-f]+$/, ".evidence/OBJECT", line)
    return line
}
# Print a tree. Its lines have the order of the real names, and the name of a
# release generation is the digest of its certificate. So generations that are
# beside each other come in the order of their numbers, each with its own files.
function listed(file, prefix,    line, row, rows, of, above, n, m, at, best, done) {
    rows = 0
    while ((getline line < file) > 0) {
        row[++rows] = line
        of[rows] = above[rows] = ""
        if (match(line, /\/releases\/[0-9a-f]+/) && RLENGTH == 74 && (substr(line, RSTART + 10, 64) in number)) {
            of[rows] = substr(line, RSTART + 10, 64)
            above[rows] = substr(line, 1, RSTART)
        }
    }
    close(file)
    for (n = 1; n <= rows; n = m) {
        for (m = n + 1; of[n] != "" && m <= rows && of[m] != "" && above[m] == above[n]; m++) { }
        do {
            best = 0
            for (at = n; at < m; at++)
                if (!(at in done) && (!best || number[of[at]] < number[of[best]])) best = at
            if (best) { done[best] = 1; print prefix clean(place(row[best])) }
        } while (best)
    }
}
function each(file, learning, prefix,    line, part, base) {
    while ((getline line < file) > 0) {
        if (learning) {
            if (build == "") {
                learn(line, "(stage S0, build ", "build")
                learn(line, "\"build\":\"", "build")
                learn(line, "\"toolchain\":\"", "build")
                if (line ~ /^Makoto /) learn(line, "  ", "build")
            }
            learn(line, "\"plan_digest\":\"", "plan")
            learn(line, "Plan digest  ", "plan")
            learn(line, "\"source_plan_digest\":\"", "plan")
            learn(line, "\"approval_digest\":\"", "approval")
            learn(line, " refused before building: its approval digest is ", "approval")
            # foreign.json is a record of another toolchain, and its digest is the same for all.
            if (line !~ /foreign\.json/) learn(line, " its recomputed approval digest is ", "approval")
            # The kernel of a native profile is a part of the toolchain, so its replay base
            # depends on the build, and the evidence that names the base too. A base or
            # evidence for Lean is the same for every program and stays.
            if (line ~ /using kernel /) native = line ~ /using kernel makoto-linear /
            if (line ~ /makoto-linear\/[0-9] replay base / || native && line ~ /prepared replay base /) learn(line, " replay base ", "base")
            if (line ~ /"kind":"proof-coverage"/ && line ~ /"profile":"makoto-linear\//) learn(line, "\"base\":\"", "base")
            if (line ~ /^  "base": "sha256:/) base = line
            if (line ~ /^  "profile": "makoto-linear\//) { learn(base, "\"base\": \"", "base"); base = "" }
            if (native) {
                learn(line, "\"evidence\": \"", "evidence")
                learn(line, " bundle has no object ", "evidence")
                if (match(line, /evidence file `[0-9a-f]+`/)) name("sha256:" substr(line, RSTART + 15, RLENGTH - 16), "evidence")
            }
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
            # on, and the directory of a package that it cannot freeze. The baseline of a
            # certificate has the replay base in it.
            if (line ~ /"kind":"compat"/ || line ~ /"compatibility":\[/) {
                learn(line, "\"certificate\":\"", "compatibility")
                learn(line, "\"baseline\":\"", "baseline")
                if (line ~ /"certificate":"|"reason":"cannot freeze /) learn(line, "\"proposal_digest\":\"", "proposal")
            }
            if (line ~ / by certificate sha256:/) { learn(line, " by certificate ", "compatibility"); bound = 1 }
            if (line ~ /  unchecked: cannot freeze /) bound = 1
            if (line ~ /^ +Proposal sha256:/) { if (bound) learn(line, "Proposal ", "proposal"); bound = 0 }
            learn(line, ".ofuda (", "certificate")
            learn(line, ".ofuda strictly (", "certificate")
            learn(line, "\"artifact\":\"", "program")
            learn(line, "\"ofuda\":\"", "certificate")
            if (line ~ /^Makoto /) listing = 0
            if (listing) learn(line, "  ", "approval")
            if (line == "Approval digests (--expect-plan)") listing = 1
        } else {
            if (line ~ /^kamotsu — the Makoto build tool/ || line ~ /^makotoc — the Makoto compiler driver/) { print prefix "(the help)"; break }
            # The words after this are those of the installed git.
            sub(/git failed: [^"]*/, "git failed: (message)", line)
            # Systems number this error differently. With `numbers` the number stays.
            if (!numbers) sub(/Too many levels of symbolic links \(os error [0-9]+\)/, "Too many levels of symbolic links", line)
            line = place(line)
            sub(/run [0-9a-f]+ for /, "run RUN for ", line)
            sub(/"run":"[0-9a-f]+"/, "\"run\":\"RUN\"", line)
            # The recipe, the target and the tools of this host.
            sub(/linked .* \([0-9]+ bytes, /, "&#", line)
            sub(/[0-9]+ bytes, #/, "N bytes, ", line)
            sub(/built [0-9]+ bytes under/, "built N bytes under", line)
            # Only the five native recipe names from rc_target. Keep the version.
            gsub(/cc-(macos-arm64|windows-(arm64|x86_64)|linux-(arm64|x86_64)-musl)\//, "cc-HOST/", line)
            sub(/"target":"[a-z0-9_]+-[^"]*"/, "\"target\":\"HOST\"", line)
            sub(/"native_tools":\{"compiler".*,"status":"resolved"\},"operation"/, "\"native_tools\":{\"status\":\"resolved\"},\"operation\"", line)
            if (tools && line ~ /^  /) continue
            tools = 0
            if (sub(/ for [^ ]*  sha256:[0-9a-f]+$/, " for HOST (compiler, linker, SDK and inspector identities)", line)) tools = 1
            sub(/ for [^ ]* \(compiler/, " for HOST (compiler", line)
            print prefix clean(release_path(line, "status"))
        }
    }
    close(file)
}
$1 == "native" { split($0, paths, "\t"); next }
$1 == "release" { release[$2] = $0; next }
{ step[++steps] = $0 }
END {
    for (n = 1; n <= steps; n++) {
        split(step[n], f, " ")
        if (f[1] == "run" || f[1] == "show") each(logs f[2] ".out", 1, "")
        if (f[1] == "run") each(logs f[2] ".err", 1, "")
    }
    for (n = 1; n <= steps; n++) {
        split(step[n], f, " ")
        if (f[1] == "run" && (f[2] in release)) split(release[f[2]], files, "\t")
        else if (f[1] == "run" && step[n] ~ / build --release /) files[4] = ""
        rest = step[n]
        sub(/^[a-z]+ /, "", rest)
        if (f[1] == "note") { print "# " clean(rest); continue }
        sub(/^[0-9]+ /, "", rest)
        if (f[1] == "tree") { print "# tree " clean(rest); listed(logs f[2] ".out", "  "); continue }
        if (f[1] == "show") { print "# show " clean(release_path(rest, f[1])); each(logs f[2] ".out", 0, "  "); continue }
        sub(/^[0-9]+ /, "", rest)
        print "$ " clean(release_path(rest, "run"))
        each(logs f[2] ".out", 0, "  ")
        each(logs f[2] ".err", 0, "! ")
        if (f[3] != 0) print "[" f[3] "]"
    }
}
