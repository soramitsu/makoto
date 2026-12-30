# Parse the restricted TOML spelling in the two reviewed source tables.
# Reject unexpected syntax, duplicate sections and duplicate keys.
function fail() {print FILENAME ":" FNR ": invalid library pin table" > "/dev/stderr"; bad=1; exit 1}
function hexdigits(s,n) {return length(s)==n && s ~ /^[0-9a-f]+$/}
function finish() {
  if (!section) return
  if (kind=="libraries" && file==1) {
    if (count!=3 || !hexdigits(field["revision"],40) || !hexdigits(field["sha256"],64) ||
        field["url"] !~ /^https:\/\/github\.com\/[A-Za-z0-9-]+\/[A-Za-z0-9_-][A-Za-z0-9_.-]*$/) fail()
    pin[name]=field["sha256"]
  }
  if (kind=="release" && file==2) {
    if (count!=3 || !(name in pin) || field["patch"] !~ /^[A-Za-z0-9_-]+\.patch$/ ||
        !hexdigits(field["sha256"],64) || !hexdigits(field["patch_sha256"],64)) fail()
    print "patch",field["patch"],field["patch_sha256"]
    pin[name]=field["sha256"]
  }
}
# Git for Windows can check out TOML with CRLF. Strip only the line ending
# before matching the restricted grammar. The patch bytes stay unchanged.
{sub(/\r$/, "")}
/^#/ || /^$/ {next}
/^\[[A-Za-z0-9_.-]+\]$/ {
  finish()
  file=(FILENAME==ARGV[1]?1:2)
  count=0
  for (k in field) delete field[k]
  section=substr($0,2,length($0)-2)
  if (seen[file,section]++) fail()
  n=split(section,p,/\./)
  kind=p[1]
  name=p[2]
  if (kind=="linked_services" && file==2 && n==1) next
  if (n!=2 || name !~ /^[A-Za-z][A-Za-z0-9_-]*$/ || length(name)>64) fail()
  if (kind!="libraries" && (file==1 || (kind!="services" && kind!="release"))) fail()
  next
}
/^[A-Za-z0-9_-]+ = "[a-zA-Z0-9.\/:_-]+"$/ {
  if (!section || $1 in field) fail()
  field[$1]=substr($3,2,length($3)-2)
  count++
  next
}
{fail()}
END {
  if (bad) exit 1
  finish()
  n=split("sha2 norito simdutf8",names," ")
  for (i=1;i<=n;i++) {
    if (!(names[i] in pin)) fail()
    print "library",names[i],pin[names[i]]
  }
}
