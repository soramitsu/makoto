# Shared native checkers for register and stack replay. The complete
# inventory uses the same binaries for all four stack stages.
stack_prepare() {
    if [ -z "${MAKOTO_SLOT_STACK:-}" ]; then MAKOTO_SLOT_STACK=$(literal_build release/slot_stack); fi
    if [ -z "${MAKOTO_RETURN_REPLAY:-}" ]; then MAKOTO_RETURN_REPLAY=$(literal_build release/return_replay); fi
    if [ -z "${MAKOTO_LINKED_FLOW:-}" ]; then MAKOTO_LINKED_FLOW=$(literal_build linked_flow); fi
    if [ -z "${MAKOTO_LINK_MARKS:-}" ]; then MAKOTO_LINK_MARKS=$(literal_build release/link_marks); fi
    export MAKOTO_SLOT_STACK MAKOTO_RETURN_REPLAY MAKOTO_LINKED_FLOW MAKOTO_LINK_MARKS
}
