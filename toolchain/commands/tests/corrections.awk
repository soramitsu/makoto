# Correct a transcript of kamotsu 48cecfbf to what the package tool prints on
# purpose:
#   check.sh --record KAMOTSU PART | awk -f corrections.awk > PART.txt
# Every other line of the .txt files is that of kamotsu.

# Later revisions show control characters in an excerpt as escapes
# such as \t, and the mark moves with them.
/^!  *[0-9]+ \| .*\t/ { gsub(/\t/, "\\t"); print; wider = 1; next }
wider { sub(/\| /, "|  "); wider = 0 }

# `fmt` of a file that is not UTF-8 ended in a panic. Later revisions place
# the offset at the start of its character.
/^! $/ { if (blank) print "! "; blank = 1; next }
blank && /^! thread .* panicked at crates\/makoto-base\/src\/span.rs/ {
    blank = 0
    panic = 1
    print "! error[E0001]: source file is not well-formed UTF-8"
    print "!   --> src/bytes.mkt:2:4"
    print "!    |"
    print "!  2 | // \357\277\275"
    print "!    |    ^"
    print "!       Misogi  2 files checked, 0 not in canonical format"
    next
}
blank { print "! "; blank = 0 }
panic { if ($0 == "[101]") { print "[1]"; panic = 0 } next }

# tests/help.txt is the help of the later revisions.
/^# The help differs from tests\/help.txt$/ { print "# The help is that of tests/help.txt"; next }
# The emission of inlinable Rust is gone, and with it a line of this help.
/^# The help differs from tests\/makotoc-help.txt$/ { print "# The help is that of tests/makotoc-help.txt"; next }

# Later revisions refuse a path that ends in a directory before they open
# anything.
/cannot write plan record [^ ]*\/\.?: / { sub(/(Not a directory|No such file or directory) \(os error [0-9]+\)/, "expected a file name") }

# The reasons of the wasmi library are not repeated word for word.
/^! .*invalid generator Wasm: magic header not detected/ {
    sub(/magic header not detected.*/, "not a WebAssembly 1 module (at offset 0)")
    print
    skipping = 1
    next
}
skipping { if (/^! \] \(at offset 0x0\)$/) skipping = 0; next }
/invalid generator Wasm: magic header not detected/ {
    sub(/invalid generator Wasm: [^"]*/, "invalid generator Wasm: not a WebAssembly 1 module (at offset 0)")
}

# A build history with other fields is refused without the place that serde
# names. Later revisions open the file before they look at its kind
# or follow a link.
/cannot read build history/ {
    sub(/build-history-v1.json: (missing field|invalid length|invalid type|invalid value|unknown variant|unknown field)[^"]* at line [0-9]+ column [0-9]+/,
        "build-history-v1.json: the file does not have the fields of a build history")
    sub(/build-history-v1.json: Is a directory \(os error 21\)/, "build-history-v1.json: expected a regular file")
    # A link is refused. 48cecfbf read the manifest behind it.
    sub(/build-history-v1.json: expected value at line 1 column 2/, "build-history-v1.json: Too many levels of symbolic links")
}

# A lock is read only from a regular file (bounds.sh).
$0 == "# The named pipe is read" { $0 = "# The named pipe is refused: Invalid argument" }

# The places and the wording of the serde library are not repeated. Later
# revisions open a plan record only when it is a regular file, and do not
# replace another kind of file with one.
/cannot use plan record/ {
    sub(/missing field `schema` at line 1 column 2/, "missing or invalid field `schema`")
    sub(/: invalid length 0, expected struct PlanRecord with 13 elements at line 1 column 2$/, ": a plan record is an object")
    sub(/: invalid type: map, expected a sequence at line 1 column 492$/, ": missing or invalid field `host_libraries`")
    if (match($0, /: unknown field `[^`]*`, expected one of /)) $0 = substr($0, 1, RSTART + RLENGTH - length(", expected one of ") - 1)
    sub(/: Is a directory \(os error 21\)$/, ": expected a regular file")
}
/cannot write plan record/ { sub(/: Is a directory \(os error 21\)$/, ": expected a regular output file") }
/: not JSON: expected ident at line 1 column 2$/ { sub(/: expected ident at line 1 column 2$/, "") }

# A release with a runtime takes the recipe with the static provider when its
# program names TLS or cryptography. That recipe is newer, see provider.sh.
/^# plan --workspace --release / { released = 1 }
released && /^#   (tls_verified|chacha_seal|bls_sign): recipe 1$/ { sub(/1$/, "3") }
{ print }
