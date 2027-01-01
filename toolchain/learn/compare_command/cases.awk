# Splits cases.txt into numbered sources and a list of the comparisons.
#   == NAME            starts a source
#   -+ all|one A ~> B  changes the source of the next comparison only
#   -- MODE A B ok KEY=VALUE.. | no TEXT
#      facts.awk has the other facts that may follow ok
# \n stands for a line end in A and B.
function shown(s) { gsub(/\\n/,"\n",s); return s }
function change(s,kind,from,to,  at,out) {
    out = ""; at = index(s,from)
    if (at == 0) { print "no such text in " name ": " from > "/dev/stderr"; exit 1 }
    while (at > 0) {
        out = out substr(s,1,at-1) to; s = substr(s,at+length(from)); at = index(s,from)
        if (kind == "one") break
    }
    return out s
}
/^== / { name = substr($0,4); source = ""; edits = 0; next }
/^-\+ / {
    kind = $2; rest = substr($0,8); cut = index(rest," ~> ")
    if (cut == 0) { cut = length(rest)-2; if (substr(rest,cut) != " ~>") exit 1 }
    edits++; kinds[edits] = kind; froms[edits] = shown(substr(rest,1,cut-1)); tos[edits] = shown(substr(rest,cut+4)); next
}
/^-- / {
    text = source
    for (i = 1; i <= edits; i++) text = change(text,kinds[i],froms[i],tos[i])
    if (edits > 0 || !(name in base)) { count++; file = dir "/" count ".mkt"; printf "%sfn main() {}\n", text > file; close(file) }
    at = count
    if (edits == 0) { if (name in base) at = base[name]; else base[name] = count }
    printf "%d %s %s\n", at, name, substr($0,4) > (dir "/list")
    edits = 0; next
}
{ source = source $0 "\n" }
