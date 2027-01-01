# Registry index files and their differences.
if [ "${replay:-}" != part ]; then echo "$0: check.sh runs this part" >&2; exit 2; fi
. "$shared/lib.sh"
. "$parts/objects.lib"
revision=0123456789012345678901234567890123456789
sum=0123456789012345678901234567890123456789012345678901234567890123
other=abcdefabcdefabcdefabcdefabcdefabcdefabcd
count=0

# check TEXT  The digest of an index with this text and a final line feed.
check() {
    count=$((count + 1))
    printf '%s\n' "$1" > "$count.toml"
    run registry digest "$count.toml"
}

# bytes FORMAT  The same for a text with octal escapes and no line feed.
raw() {
    count=$((count + 1))
    printf "$1" > "$count.toml"
    run registry digest "$count.toml"
}

head='format = 1
registry = "main"'

# entry NAME VERSION [URL [REVISION [SHA256]]]  One release.
entry() {
    printf '[[packages]]\nname = "%s"\nversion = "%s"\nurl = "%s"\nrevision = "%s"\nsha256 = "%s"' \
        "$1" "$2" "${3:-https://github.com/o/r}" "${4:-$revision}" "${5:-$sum}"
}
one=$(entry a 1.0.0)

# Accepted documents.
check "$head"
check 'registry = "main"
format = 0x1'
check "$head
packages = []"
check "$head
$one"
run --message-format json registry digest "$count.toml"
run --package missing registry digest "$count.toml"
run registry digest "./$count.toml"
run registry digest "$PWD/$count.toml"
check "$head
$one
yanked = false"
check "$head
$one
yanked = true"
check "$head
$one
yanked = true
advisory = \"Use 1.0.1\""
check "$head
$one
advisory = \"tab\\t quote\\\" slash/ back\\\\ bell\\u0007 del\\u007f nul\\u0000 \\b\\f\\r\\n \\u2028 \\U0001F600 é\""
check "$head
$one
advisory = '''
two
lines'''"
check "$head
[[packages]]
sha256 = \"$sum\"
revision = \"$revision\"
\"url\" = \"https://github.com/o/r\"
'version' = '1.0.0'
\"n\\u0061me\" = \"a\""
check "$head
packages = [
  [\"a\", \"1.0.0\", \"https://github.com/o/r\", \"$revision\", \"$sum\", false, \"note\"], # an array gives the fields in order
  [\"b\", \"1.0.0\", \"https://github.com/o/r\", \"$revision\", \"$sum\", true, \"note\", 7],
  { name = \"c\", version = \"1.0.0\", url = \"https://github.com/o/r\", revision = \"$revision\", sha256 = \"$sum\" },
]"
check "$head
$(entry b 1.0.0)
$(entry a 1.0.0)
$(entry a 1.0.10)
$(entry B 0.0.0)
$(entry a 1.0.9)
$(entry a 4294967295.0.0)
$(entry a-b 1.0.0)
$(entry a1 1.0.0)"
check "$head
$(entry a 1.0.9)
$(entry a1 1.0.0)
$(entry a 4294967295.0.0)
$(entry B 0.0.0)
$(entry a-b 1.0.0)
$(entry a 1.0.10)
$(entry b 1.0.0)
$(entry a 1.0.0)"
raw '\357\273\277format = 1\r\nregistry = "main"\r\n'
raw 'format = 1\nregistry = "main"'

# Values that the index refuses.
check 'format = 0
registry = "main"'
check 'format = 2
registry = "a b"'
check 'format = 4294967295
registry = "main"'
check 'format = 1
registry = ""'
check 'format = 1
registry = "a b"'
for name in '' 9a 'a b' é "a'b" 'a\"b\\\t\n' '\u0301\u00ad\u0085\u200b\uE000\U0001F600'; do
    check "$head
$(entry "$name" 1.0.0)"
done
for version in '' 1 1.0 1.0.0.0 1.0.x 01.0.0 1.0.4294967296 1.0.0-a ' 1.0.0' 'é'; do
    check "$head
$(entry a "$version")"
done
for url in http://github.com/o/r https://github.com/ https://github.com/o https://github.com/o/ https://github.com//r \
    https://github.com/o/r/ https://github.com/o/r/s https://github.com/o/.r https://github.com/o_/r \
    https://gitlab.com/o/r https://github.com/o/r?x https://github.com/é/r; do
    check "$head
$(entry a 1.0.0 "$url")"
done
for url in https://github.com/-/_ https://github.com/O-1/r.git https://github.com/o/-.._; do
    check "$head
$(entry a 1.0.0 "$url")"
done
check "$head
$(entry a 1.0.0 https://github.com/o/r "${revision}0")"
check "$head
$(entry a 1.0.0 https://github.com/o/r ABCDEFABCDEFABCDEFABCDEFABCDEFABCDEFABCD)"
check "$head
$(entry a 1.0.0 https://github.com/o/r "$revision" "${sum%?}")"
check "$head
$(entry a 1.0.0 https://github.com/o/r "$revision" "${sum%?}g")"
for note in '' ' ' '\t\r\n' '\u3000\u0085\u00a0\u1680\u2007\u2028\u202f\u205f'; do
    check "$head
$one
advisory = \"$note\""
done
check "$head
$one
advisory = \"\\u200b\""
check "$head
$one
$one"
check "$head
$one
$(entry b 1.0.0)
$one
yanked = true
$(entry a 1.0.1)"
check "$head
$one
$(entry a 1.0.1 https://github.com/o/s)"
check "$head
$(entry b 1.0.0)
$(entry b 1.0.0)
$(entry a 1.0.10 https://github.com/o/s)
$(entry a 1.0.0)
$(entry a 1.0.9)"

# Types.
for value in '"1"' 1.0 -1 4294967296 -9223372036854775808 true '[1]' '[]' '{ a = 1 }' '{}' 1979-05-27 07:32:00 \
    1979-05-27T07:32:00Z "'''1'''" '"a\nb"'; do
    check "format = $value
registry = \"main\""
done
for value in 1 0x10 0o17 0b11 1_000 +5 -0 9223372036854775807 false '[ "main" ]' '{ main = 1 }' 12:00:00 \
    1.50 +1.5 1e3 1E3 1.5e20 1e-7 -1.25e-3 1_0.2_5 0.1e1 -0.0 0.0 1e16 123456789012345680.0 0.30000000000000004 \
    nan +nan -nan inf +inf -inf; do
    check "registry = $value
format = 1"
done
check "registry = \"\"\"
a
b\"\"\"
format = 'x'"
check "format = \"\"\"
a
b\"\"\"
registry = 1"
for value in 1 '"x"' '{}' '{ x = 1 }' '[1]' '["x"]' '[[]]' '[["a"]]' '[["a", 1]]' '[{}]' '[{}, 1]' '[ { x = 1 } ]' '[true]' \
    '[1.5]' '[1979-05-27]' '[
  1,
]'; do
    check "$head
packages = $value"
done
check "$head
packages = [[\"a\", \"1.0.0\", \"https://github.com/o/r\", \"$revision\", \"$sum\"]]"
check "$head
packages = [[\"a\", \"1.0.0\", \"https://github.com/o/r\", \"$revision\", \"$sum\", false]]"
check "$head
packages = [[\"a\", \"1.0.0\", \"https://github.com/o/r\", \"$revision\", \"$sum\", \"false\"]]"
for field in name version url revision sha256; do
    check "$head
$(entry a 1.0.0 | sed "s/^$field = .*/$field = 1/")"
    check "$head
$(entry a 1.0.0 | sed "/^$field = /d")"
done
for line in 'yanked = 1' 'yanked = "true"' 'yanked = [
1]' 'yanked = { a =1}' 'yanked.x = 1' '[packages.yanked]' '[packages.yanked.x]
y = 1' '[[packages.yanked]]
x = 1' 'advisory = 1' 'advisory = false' 'advisory = [ "x" ]' 'extra = 1' 'Name = "x"' '"" = 1' '[packages.extra]
x = 1' '[[packages.extra]]' '[packages.extra.more]'; do
    check "$head
$one
$line"
done

# The places of tables.
check ''
check '# note

format = 1'
check '

format = 1'
check '  format = 1 # note'
check 'registry = "main" # é
x.y = 1'
check 'registry = "main"
"é" = 1'
check '  [registry]  # note
format = 1'
check '[registry]  # note'
check '[ registry ]
format = 1'
check '[ "registry" ] # note
format = 1'
check '[registry.x]
y = 1
[registry]
z = 1'
check '[registry.x]
[registry.y]'
check 'registry . x = 1
registry.y = 2'
check '[packages]'
check '[packages.x]
y = 1'
check "$one"
check "[[packages]]
[other]"
check "$head
  [[packages]] # note"
check "$head
[[ packages ]] # note
name = 'a'"
check "$head
$one

[[packages]]
name = 'b'"
check "$head
$one
advisory = '''
[[packages]]
'''
$one
yanked = [
[[1]],
]
$one"
check "$head
$one
advisory = '''
[[packages]]
'''
 [[ packages ]] # note
name = 'b'"
check "$head
$one
[packages.yanked]
x = 1
$(entry b 1.0.0)"
check "$head
$one
$(entry b 1.0.0)
[packages.yanked]
x = 1"
check "$head
$one
$(entry b 1.0.0)
[[packages]]
$one"
check "$head
other = 1"
check "$head
\"o\\u0074her\" = 1"
check "$head
[other]
x = 1"
check "$head
[[other]]"
check "$head
[other.x]"
raw 'format = 1\r\nother = 2\r\n'
raw 'format = 1\r\n[registry] \r\nother = 2\r\n'
raw 'format = 1\nregistry = 2'
raw 'other'
raw 'other = 1'

# Syntax.
for text in 'format' 'format =' 'format = 1 2' 'format = 1
format = 1' 'format = 1
registry = "a' "$one
[packages]" "$one
[packages.name.x]" 'packages = []
[[packages]]' '[packages' 'format = 01' 'format = 99999999999999999999' 'format = [1' 'format = "\x"' "registry = '''"; do
    check "$text"
done
raw 'format = 1\000'
raw 'registry = "\001"'

# Files.
raw 'registry = "\377"'
raw 'registry = "a\303'
raw 'registry = "\355\240\200"'
raw 'registry = "\342\202a"'
raw 'registry = "\360\237\230a"'
raw '\360\237'
run registry digest missing.toml
run registry digest missing/index.toml
run registry digest 1.toml/x
run registry digest 1.toml/
run registry digest ''
run --message-format json registry digest missing.toml
run --message-format json registry digest 20.toml
mkdir directory
ln -s 1.toml link.toml
ln -s missing dangling.toml
ln -s loop loop
ln -s . here
mkfifo pipe
cp 1.toml closed.toml
chmod 000 closed.toml
run registry digest directory
run registry digest link.toml
run registry digest dangling.toml
run registry digest loop
run registry digest loop/x
run registry digest here/1.toml
run registry digest here/
run registry digest pipe
run registry digest /dev/null
run registry digest closed.toml
odd registry digest "$(printf 'a\n\033b.toml')"

# Differences. put NAME TEXT writes an index.
put() { printf '%s\n' "$2" > "$1.toml"; }
put empty "$head"
put base "$head
$one
$(entry a 1.0.1)
$(entry b 1.0.0 https://github.com/o/b)"
put sorted "$head
$(entry b 1.0.0 https://github.com/o/b)
$(entry a 1.0.1)
$one"
put more "$head
$one
$(entry a 1.0.1)
$(entry a 1.0.10)
$(entry a 1.0.2)
$(entry b 1.0.0 https://github.com/o/b)
$(entry B 1.0.0 https://github.com/o/b)
$(entry c 1.0.0)
advisory = \"new \\\"c\\\" \\t é\""
put notes "$head
$one
yanked = true
$(entry a 1.0.1)
advisory = \"x\"
$(entry b 1.0.0 https://github.com/o/b)
yanked = true
advisory = \"y\""
put less "$head
$(entry a 1.0.1)"
put rewritten "$head
$one
yanked = true
$(entry a 1.0.1 https://github.com/o/r "$other")
$(entry b 1.0.0 https://github.com/o/b "$revision" "$(printf %s "$sum" | tr 0 f)")"
put moved "$head
$(entry a 1.0.0 https://github.com/new/r)
$(entry a 1.0.1 https://github.com/new/r)
$(entry a 1.0.2 https://github.com/new/r)
$(entry a 1.0.10 https://github.com/new/r)
$(entry b 1.0.0 https://github.com/o/b)"
put replaced "$head
$(entry a 2.0.0 https://github.com/new/r)"
put renamed 'format = 1
registry = "other"'
put broken 'format = 1'
for pair in 'empty empty' 'empty base' 'base empty' 'base base' 'base sorted' 'base more' 'more base' 'base notes' \
    'notes base' 'base less' 'less base' 'base rewritten' 'rewritten base' 'base moved' 'moved base' 'base replaced' \
    'more notes' 'base renamed' 'renamed base' 'base broken' 'broken base' 'broken missing' 'base missing' 'missing base'; do
    set -- $pair
    run registry diff "$1.toml" "$2.toml"
    run --message-format json registry diff "$1.toml" "$2.toml"
done
run --classroom registry diff base.toml rewritten.toml
