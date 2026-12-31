# Print one line for every scalar in a JSON text, with its path:
#   .obligations[0].class "assert"
# An empty list or record is a line too. The input has every structural
# character on a line of its own, as `flat` in lib.sh writes it, because awk
# is slow on one long line.
function prefix() { return depth == 0 ? "" : kind[depth] == "[" ? path[depth] "[" (count[depth]) "]" : path[depth] "." key[depth] }
function scalar(value) { if (named[depth] || kind[depth] == "[") { print prefix() " " value; filled[depth] = 1; named[depth] = 0 } else { key[depth] = substr(value, 2, length(value) - 2); filled[depth] = 1 } }
function open(c,    at) { at = prefix(); if (depth) { filled[depth] = 1; named[depth] = 0 } depth++; kind[depth] = c; path[depth] = at; count[depth] = 0; filled[depth] = 0; named[depth] = 0 }
function close_(c) { if (!filled[depth]) print path[depth] " " kind[depth] c; depth-- }
$0 == "" { next }
text {
    if (escaped) { word = word $0; escaped = 0; next }
    if ($0 == "\\") { word = word $0; escaped = 1; next }
    word = word $0
    if ($0 == "\"") { text = 0; scalar(word) }
    next
}
$0 == "\"" { text = 1; word = $0; next }
$0 == "{" || $0 == "[" { open($0); next }
$0 == "}" || $0 == "]" { close_($0); next }
$0 == ":" { named[depth] = 1; next }
$0 == "," { if (kind[depth] == "[") count[depth]++; next }
{ gsub(/^ +| +$/, ""); if ($0 != "") scalar($0) }
