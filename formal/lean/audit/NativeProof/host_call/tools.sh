# The reader of the production code around the audited arithmetic checker.
# Sourced with $here (this audit), $root and a private $work directory set.
# HOST_CALL names a finished program.
host_call_program() {
    if [[ -z ${HOST_CALL:-} ]]; then
        mkdir "$work/host_call"
        cp -R "$here/host_call"/{Kamotsu.toml,src} "$work/host_call/"
        "${KAMOTSU:-kamotsu}" --package "$work/host_call" build >&2
        HOST_CALL=$work/host_call/target/debug/host_call
    elif [[ $HOST_CALL != /* ]]; then
        HOST_CALL=$PWD/$HOST_CALL
    fi
}

# host_reviewed: the production source has the reviewed text, and nothing but
# the driver changes the settings of its interpreter.
host_reviewed() {
    "$HOST_CALL" source outcome "$root" "$here/host_call" > "$work/reviewed.lean"
    cmp "$work/reviewed.lean" "$here/RuntimeRefinementSource.lean"
}

# host_model MODEL UNIT WRITE: compare the production source with
# reviewed.txt and the lifted model with UNIT.lean, or write it.
host_model() {
    "$HOST_CALL" source "$1" "$root" "$here/host_call" > "$work/$2.lean"
    if (( $3 )); then cp "$work/$2.lean" "$here/$2.lean"
    else cmp "$work/$2.lean" "$here/$2.lean"; fi
}
