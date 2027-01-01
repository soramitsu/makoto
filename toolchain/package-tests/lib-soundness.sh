# A fixture of kotowari/06-bootstrap.md section 4 under the Lean profile, whose
# admission of definitions and proof terms these parts are about.
fixture() { # NAME
    copy "$fixtures/soundness/$1" "$1"
    once "$1/Kamotsu.toml" '[toolchain]' '[toolchain]
proof_profile = "saniwa/0.1"'
    note "$1"
}
# The compiler refuses a goal that stays open. `prove` names the open goals,
# with the number of the others, and a release is refused for the same ones.
stays_open() { # NAME
    fixture "$1"
    json --package "$1" check
    refuses
    json --package "$1" prove
    refuses every
    json --package "$1" build --release --unreviewed
    refuses
    unpublished "$1"
}
# With 1. On a host that is too busy Lean can be stopped, which ends with 3.
refuses() {
    must test "$status" = 1
    brief "$@"
}
