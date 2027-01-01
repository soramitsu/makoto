# Turn the ten original BLAKE2 tests into functions that print the number of
# each true assertion and return false at the first false one.
/^#\[test\]$/ { getline; name = $2; sub(/\(.*/, "", name); print "pub fn " name "() -> bool uses io {"; test = 1; next }
test && /^}$/ { print "    true"; test = 0 }
test && /^ +assert / { sub(/assert /, "if !("); site++; open = 1 }
open && /;$/ { sub(/;$/, ") { return false; } print_uint(" site "); println();"); open = 0 }
{ print }
