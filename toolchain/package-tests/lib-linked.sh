# A library `history` of language 0.2, whose recursive definition and
# assertions are proved apart from each other. The tool finds no other program
# on its path, so neither Lean nor a C compiler can take part.
. "$here/lib.sh"
export KAMOTSU_JOBS=1
without_path /absent
history_of() { # DIRECTORY SOURCE_FILE [CONTRACT_FILE]
    mkdir -p "$1/src"
    cat > "$1/Kamotsu.toml" << 'END'
[package]
name = "history"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["history"]
END
    cp "$2" "$1/src/history.mkt"
    [ -z "${3:-}" ] || cp "$3" "$1/src/history.spec.mkt"
}
build() { # DIRECTORY
    json --package "$1" build --release --unreviewed --native-proofs
    brief
}
verify() { # DIRECTORY
    # A Windows release pointer preserves the spelling of the package path.
    # Both it and a release symlink must name the same absolute generation.
    verify_out=$(released "$work/$1")
    json --package "$1" verify --unreviewed "$verify_out/history.ofuda" "$verify_out/history"
    brief
}
# A release that is verified, and the same bytes again from the sources and
# the lock alone.
released_history() { # DIRECTORY SOURCE_FILE [CONTRACT_FILE]
    history_of "$@"
    build "$1"
    verify "$1"
    first=$(released "$1")
    flat "$first/history.ofuda" | grep -E '^\.(assumptions|toolchain\.saniwa_profile)|^\.obligations\[[0-9]+\]\.(axioms|class|id|status)' | record 'the certificate'
    rm -rf again
    shift
    history_of again "$@"
    cp "${first%/target/*}/Kamotsu.lock" again/Kamotsu.lock
    json --package again build --release --unreviewed --locked
    brief
    must cmp again/Kamotsu.lock "${first%/target/*}/Kamotsu.lock"
    must diff -r "$(released again)" "$first"
    note 'The rebuilt release and the lock are the same'
}
# Evidence with every weight zero. Its form and both references to it are
# right, so only the replay can see that it proves nothing.
zero_weights() { # DIRECTORY ID PROFILE TRANSLATION
    zero_in=$(released "$1")
    zero_object=$zero_in/history.evidence/$(evidence_of "$zero_in/history.ofuda" "$2")
    must test -f "$zero_object"
    flat "$zero_object" > "$log/zero"
    must grep -qxF ".id \"$2\"" "$log/zero"
    must grep -qxF ".profile \"$3\"" "$log/zero"
    must grep -qxF ".translation \"$4\"" "$log/zero"
    must grep -q '^\.weights\[[0-9]*\]\[[0-9]*\] [^0]' "$log/zero"
    if grep '^\.weights' "$log/zero" | grep -Evq '^\.weights(\[[0-9]+\]\[[0-9]+\] |\[[0-9]+\] \[\]$)'; then echo "$0: other weights than expected" >&2; exit 1; fi
    cp "$zero_object" zeroed
    graft zeroed "$(sed -n 's/^\(\.weights\[[0-9]*\]\[[0-9]*\]\) .*/set \1 0/p' "$log/zero")"
    rm -rf kept
    cp -R "$zero_in" kept
    present "$zero_in/history.ofuda" "$2" zeroed
    note "the weights of $2 are zero"
    verify "$1"
    rm -rf "$zero_in"
    cp -R kept "$zero_in"
}
# The release is refused for one goal.
stays_open() { # DIRECTORY SOURCE_FILE [CONTRACT_FILE]
    history_of "$@"
    build "$1"
    unpublished "$1"
}
