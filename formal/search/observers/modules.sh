#!/bin/sh
# Print the modules that a program needs, each after the ones that it uses.
#   modules.sh MAIN.mkt DIR...
# The current directory is a source tree. MAIN and the DIRs may be elsewhere.
# A module M of the tree or of a DIR is needed where a needed source has the
# words M::. The names of standard modules come last, as lines "std NAME".
# The two modules of toolchain/host, which the build script adds, are left out,
# but not the standard modules that they use.
set -eu
[ "$#" -ge 1 ] || { echo "usage: modules.sh MAIN.mkt DIR..." >&2; exit 2; }
main=$1
shift
for dir in std toolchain/base toolchain/core toolchain/image toolchain/syntax toolchain/validate toolchain/front \
    toolchain/interp toolchain/cgen toolchain/obligations toolchain/certify toolchain/nativeproof \
    toolchain/nativesearch "$@"; do
    [ -d "$dir" ] || { echo "modules.sh: no $dir" >&2; exit 1; }
    for file in "$dir"/*.mkt; do printf '%s\n' "$file"; done
done | LC_ALL=C awk -v main="$main" '
# The source without the contents of literals and without comments.
function plain(s) {
    gsub(/"([^"\\]|\\.)*"/,"\"\"",s)
    gsub(/\047([^\047\\]|\\.)\047/," ",s)
    sub(/\/\/.*/,"",s)
    return s
}
function add(m, found) { if (!(m in found)) { found[++found[0]] = m; found[m] = 1 } }
function scan(file, own, found,    s, at, word, before, after) {
    while ((getline s < file) > 0) {
        s = plain(s)
        before = ""
        while (match(s,/[A-Za-z_][A-Za-z_0-9]*::/)) {
            at = RSTART
            word = substr(s,at,RLENGTH-2)
            if (at > 1) before = substr(s,at-1,1)
            after = substr(s,at+RLENGTH)
            if (before != ":" && word == "std" && match(after,/^[a-z_0-9]+/)) add("std " substr(after,1,RLENGTH),found)
            else if (before != ":" && word != own) add(word,found)
            before = ":"
            s = after
        }
    }
    close(file)
}
function need(path, own,    found, k, m) {
    if (path in seen) return
    seen[path] = 1
    found[0] = 0
    scan(path ".mkt",own,found)
    if ((path ".spec.mkt") in have) scan(path ".spec.mkt",own,found)
    if ((path ".proof.mkt") in have) scan(path ".proof.mkt",own,found)
    for (k = 1; k <= found[0]; k++) {
        m = found[k]
        if (m ~ /^std /) { m = substr(m,5); if (("std/" m ".mkt") in have) need("std/" m,m) }
        else if (m in where) {
            if (where[m] == "") { print "modules.sh: two modules named " m > "/dev/stderr"; bad = 1 }
            else need(where[m],m)
        }
    }
    if (path ~ /^std\//) standard[++n] = own
    else if (path != top && !(path in host)) print path
}
{ have[$0] = 1 }
{
    path = $0
    name = path
    sub(/.*\//,"",name)
    sub(/\.mkt$/,"",name)
    if (path ~ /^std\// || name ~ /\./ || name == "main" || name == "cases") next
    sub(/\.mkt$/,"",path)
    where[name] = (name in where) ? "" : path
}
END {
    top = main
    sub(/\.mkt$/,"",top)
    host["toolchain/host/host_calls"] = host["toolchain/host/host"] = 1
    need(top,"")
    need("toolchain/host/host_calls","host_calls")
    need("toolchain/host/host","host")
    for (k = 1; k <= n; k++) print "std " standard[k]
    exit bad
}'
