# Correct a transcript of the retired kamotsu to what the package tool prints
# on purpose, with the reason of each rule. `part` is the name of the part. A
# defect does not belong here but in ../known.txt.
function same(text, count,   out) { out = ""; while (count-- > 0) out = out text; return out }
/^\$ / { n++ }

# The number of this error is 62 on macOS, where the transcripts were made.
system_name == "Linux" { sub(/symbolic links \(os error 62\)/, "symbolic links (os error 40)") }

# A combining character is printed as it is. Only the debug form of Rust
# escapes one that begins a text, and nothing depends on it.
/invalid pinned package name "\\u\{301\}/ { sub(/\\u\{301\}/, "\314\201") }

# An array or a date in place of a table is refused as such. The library of
# kamotsu took the values of an array for the fields in their order, and a
# date for a table with a field of its own. That came from the library and was
# never a form of an index or a lock, which are written with tables.
/^! invalid length [0-9]+, expected struct [A-Za-z]+ with [0-9]+ elements$/ { print "! invalid type: sequence, expected struct " $7; next }
/^! unknown field `\$__toml_private_datetime`, expected one of `name`/ { print "! invalid type: map, expected struct Entry"; next }
# The same where a value of the array was wrong: the mark is under the array.
/^\$ / { column = 0 }
part == "index" && $0 == "$ registry digest 123.toml" { column = 13; width = 8; record = "Entry" }
part == "index" && $0 == "$ registry digest 133.toml" { column = 13; width = 161; record = "Entry" }
part == "damaged" && n == 33 && /^\$/ { column = 14; width = 7; record = "Pin" }
column && /: TOML parse error at line 3, column [0-9]+$/ { sub(/[0-9]+$/, column) }
column && /^!   \|  *\^+$/ { print "!   | " same(" ", column - 1) same("^", width); next }
column && /^! invalid type: / { print "! invalid type: sequence, expected struct " record; next }
# The same where every value of the array was right.
part == "index" && last == "$ registry digest 11.toml" && /^  sha256:/ {
    print "! error[K0003]: 11.toml: invalid registry index: TOML parse error at line 4, column 3"
    print "!   |"
    print "! 4 |   [\"a\", \"1.0.0\", \"https://github.com/o/r\", \"0123456789012345678901234567890123456789\", \"0123456789012345678901234567890123456789012345678901234567890123\", false, \"note\"], # an array gives the fields in order"
    print "!   |   " same("^", 167)
    print "! invalid type: sequence, expected struct Entry"
    print "! "
    print "[1]"
    next
}
part == "damaged" && n == 66 && /^! error\[K0003\]: Kamotsu.sources.lock has a registry edge without a registry selection$/ {
    print "! error[K0003]: invalid Kamotsu.sources.lock: TOML parse error at line 10, column 5"
    print "!    |"
    print "! 10 | a = [\"x\", \"y\"]"
    print "!    |     ^^^^^^^^^^"
    print "! data did not match any variant of untagged enum DependencyRequest"
    print "! "
    next
}
{ last = $0; print }
