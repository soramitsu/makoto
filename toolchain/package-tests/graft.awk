# Edit a JSON text. The input is split as for flat.awk, and OPS has the edits
# as lines of an operation, a path as flat.awk prints it, and JSON text:
#   set .a[0].b "text"     replace a value that is there
#   drop .a[0]             remove a member or an element
#   push .a 1              add an element at the end
#   put .a "new":1         add a member to a record, at the end
#   put . "new":1          the same for the whole text
#   ahead .a.b "new":1     add a member before one that is there
# An edit whose path is not there is an error. The rest keeps its order, so
# the caller keeps the text canonical.
BEGIN {
    n = split(ENVIRON["OPS"], line, "\n")
    for (i = 1; i <= n; i++) {
        if (line[i] == "") continue
        split(line[i], f, " ")
        rest = substr(line[i], length(f[1]) + length(f[2]) + 3)
        if (f[2] == ".") f[2] = ""
        if (f[1] == "push" || f[1] == "put") { if (f[2] in more) rest = more[f[2]] "," rest; more[f[2]] = rest }
        else if (f[1] == "ahead") early[f[2]] = rest
        else { op[f[2]] = f[1]; new[f[2]] = rest }
        due[f[2]] = 1
    }
}
function where() { return depth == 0 ? "" : kind[depth] == "[" ? path[depth] "[" count[depth] "]" : path[depth] "." key[depth] }
# Before a value: its place, whether it is wanted, and what separates it.
function begin(    at) {
    at = where()
    if (off) return at
    if (at in early) {
        if (written[depth]++) printf ","
        printf "%s", early[at]
        delete due[at]
    }
    if (at in op) {
        delete due[at]
        if (op[at] == "drop") { off = depth + 1; return at }
        lead()
        printf "%s", new[at]
        off = depth + 1
        return at
    }
    lead()
    return at
}
function lead() {
    if (depth == 0) return
    if (written[depth]++) printf ","
    if (kind[depth] == "{") printf "\"%s\":", key[depth]
}
function done() { if (off == depth + 1) off = 0; named[depth] = 0; if (kind[depth] == "[") count[depth]++ }
function scalar(value) {
    if (kind[depth] == "{" && !named[depth]) { key[depth] = substr(value, 2, length(value) - 2); return }
    begin()
    if (!off) printf "%s", value
    done()
}
$0 == "" { next }
text {
    word = word $0
    if (escaped) { escaped = 0; next }
    if ($0 == "\\") { escaped = 1; next }
    if ($0 == "\"") { text = 0; scalar(word) }
    next
}
$0 == "\"" { text = 1; word = $0; next }
$0 == "{" || $0 == "[" {
    at = begin()
    if (!off) printf "%s", $0
    depth++
    kind[depth] = $0; path[depth] = at; count[depth] = 0; written[depth] = 0; named[depth] = 0
    next
}
$0 == "}" || $0 == "]" {
    if (!off && path[depth] in more) { if (written[depth]) printf ","; printf "%s", more[path[depth]]; delete due[path[depth]] }
    depth--
    if (!off) printf "%s", $0
    done()
    next
}
$0 == ":" { named[depth] = 1; next }
$0 == "," { next }
{ gsub(/^ +| +$/, ""); if ($0 != "") scalar($0) }
END { for (at in due) { print "graft: nothing at " at > "/dev/stderr"; exit 1 } }
