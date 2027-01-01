# Erase the specification text in the code of a linked Makoto source, so that long
# inputs do not run loop invariants, assertions and lemmas. It drops the clauses
# `requires`, `ensures` and `invariant`, `assert` and `ghost let` statements,
# `proof` blocks and whole lemmas. Everything else passes unchanged, with
# `decreases` among it. Text that ends inside one of these is refused. Companion
# files pass unchanged too. makoto-seed checks only their entry conditions.
#   makoto-package locked PACKAGE LOCK | awk -f erase.awk
function depth_of(line,   text, i, c, n) {
    text = line
    gsub(/"([^"\\]|\\.)*"/, "", text)
    sub(/\/\/.*/, "", text)
    code = text
    sub(/[ \t]+$/, "", code)
    n = 0
    for (i = 1; i <= length(text); i++) {
        c = substr(text, i, 1)
        if (index("([{", c)) n++
        else if (index(")]}", c)) n--
    }
    return n
}
function refuse(why) {
    print "erase.awk: line " NR ": " why > "/dev/stderr"
    failed = 1
    exit 1
}
/^#(spec|proof) / {
    if (mode != "") refuse("the code ends inside a " mode)
    companion = 1
}
companion { print; next }
{
    word = $0
    sub(/^[ \t]+/, "", word)
    # A clause ends before the next clause or the body, or with the declaration.
    if (mode == "clause" && depth == 0 && (word == "{" || word ~ /^(requires|ensures|invariant|decreases|uses) /))
        mode = ""
    if (mode == "") {
        if (word ~ /^(requires|ensures|invariant) /) mode = "clause"
        else if (word ~ /^proof \{/) mode = "block"
        else if (word ~ /^(assert|ghost let) /) mode = "statement"
        else if ($0 ~ /^(pub )?lemma /) { mode = "lemma"; body = 0 }
        else { print; next }
        depth = 0
    } else if ($0 ~ /^(#|(pub |spec |const )*(fn|lemma|struct|enum|const|use|example) )/)
        refuse("a declaration begins inside a " mode)
    if (mode == "lemma" && depth == 0 && $0 ~ /^\{/) body = 1
    depth += depth_of($0)
    if (mode == "statement" && code ~ /(^|[ \t)])by[ \t]*(\{|$)/) refuse("a proof follows an assertion")
    if (depth < 0) refuse("a bracket closes outside its clause")
    if (depth > 0) next
    if (mode == "clause") {
        if (code ~ /;$/) { print ";"; mode = "" }
    } else if (mode == "block") {
        if (code !~ /\}$/) refuse("text follows a proof block")
        mode = ""
    } else if (mode == "lemma") {
        if (body || code ~ /;$/) mode = ""
    } else if (code ~ /;$/) mode = ""
}
END { if (!failed && mode != "") refuse("the text ends inside a " mode) }
