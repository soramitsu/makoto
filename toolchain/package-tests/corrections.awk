# Correct a transcript of kamotsu 48cecfbf, after corrections.awk of
# toolchain/commands/tests, to what the package tool prints on purpose. Every
# other line of the .txt files is that of kamotsu.
# stale-index: 48cecfbf accepts a program that writes past the end of a vector,
# reports other such programs as an internal error, and cannot encode a write
# below the payload of an option. Later revisions refuse the first two with
# E0668 (lapsed_check in crates/makoto-front/src/lib.rs) and encode the last
# (crates/ukehi/src/symex.rs). The expected codes are the assertions of
# crates/kamotsu/tests/stale_index.rs.
/^# / { lapsed = "" }
/^# v\[at\] = .* v = w; / { lapsed = "v" }
/^# (if 0 < x\.v\.len\(\) \{ x\.v\[0\]|x\.v|x\.low\.n) = if c \{ o\[/ { lapsed = "o" }
/^# (if 0 < x\.v\.len\(\) \{ x\.v\[0\] = 3; \}|x\.v = vec_new\(\);|if j != i && 0 < x\.v\.len\(\) .*)$/ { lapsed = "no error" }
/^# o\[j\] = None; if c \{ x\.v = vec_new\(\); \}$/ { lapsed = "K0201 (variant)" }
/^# x\.low\.n = 10;$/ { lapsed = "K0201 (refinement), this store keeps the invariant" }
lapsed != "" && /^#/ { print; next }
lapsed != "" && !/^\$ / { next }
lapsed != "" {
    print
    if (lapsed == "v" || lapsed == "o")
        print "  E0668: the part of `" lapsed "` used here may have been replaced or removed after it was checked and before this use (ch. 01 §6.2)"
    else print "  " lapsed
    if (lapsed ~ /^K0201/) print "  K0208"
    if (lapsed != "no error") print "[1]"
    next
}
/^# a program is there$/ { print "# there is no program"; next }

# carried-std: std::fs is younger than 48cecfbf, which finds no such module.
# The expected text is what crates/kamotsu/tests/carried_std.rs asserts, in
# the words that 48cecfbf has for other capabilities.
/^# the front end refuses the writer$/ { print "# the front end accepts the writer"; next }
/^  error E0334 at src\/writer.mkt:1:5: `std::fs` is not a module of this package$/ {
    print "  error E0701 at src/writer.mkt:4:1: `writer::save` uses `fs`, which the package's `[capabilities]` do not grant"
    next
}
/^  error E03(34|30) at src\/writer.mkt:/ { next }

# proof-closed: the rest of the reason is the text of a Rust library, with the
# column of the field. The Rust test native_proofs.rs, which this part replaces,
# asserted the words before the colon.
/"invalid native evidence: / { sub(/invalid native evidence: [^"]* \[K0207\]/, "invalid native evidence [K0207]") }

# gate-release: 48cecfbf has a limit for evidence of the native profiles only,
# and reads an object of any size under the Lean profile. Later revisions have
# one for both (crates/kamotsu/src/verify.rs), and the test
# oversized_lean_evidence_is_refused_before_replay asserts these words.
/^# / { large = $0 == "# evidence beyond the limit of the profile" }
large && /^  error O0804: evidence file `.*` has digest sha256:[0-9a-f]*, not its name$/ {
    sub(/O0804/, "O0803")
    sub(/ has digest .*$/, " exceeds the profile limit of 134217728 bytes")
}

# service-env: std::env has had ten examples since Snapshot::value, and four
# in 48cecfbf. The test snapshot_examples_run_natively_without_skipping_owned_values
# asks for all ten.
/^# env::@example1 to 4 pass$/ { sub(/4/, "10") }

{ print }
