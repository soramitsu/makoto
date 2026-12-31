# A program that ends with status 0 and prints nothing has failed. The
# Python drivers refused it in run_checker of core_binding.py, and proof_call
# does it here. These functions keep that rule for the other calls, whose
# answer goes to a shell word, a pipe or /dev/null. Source this file after
# integrated_host.sh. It replaces proof_archive and take for the closure,
# concrete and runtime drivers.
# shellcheck shell=sh
#
#   answer PACKAGE ARGUMENT...  print the answer of a reader, never an empty one
#   same TEXT TEXT              equal, and not both lost by a failed lookup
#
# The shell ignores a refusal inside the words of a command. Use a plain
# assignment for a value that no later step compares.

answer() {
    proof_reader "$1"
    shift
    answered=0
    "$reader" "$@" >"$work/tmp/answer" || answered=$?
    [ "$answered" = 0 ] || return "$answered"
    [ -s "$work/tmp/answer" ] || proof_die 'invalid Core inputs'
    cat "$work/tmp/answer"
}

same() { [ -n "$1" ] && [ "$1" = "$2" ]; }

# The copy of an empty file is empty. take compares it with its source.
proof_archive() {
    if [ "$1" != read ]; then
        answer proof_archive "$@"
        return
    fi
    proof_reader proof_archive
    "$reader" "$@"
}

# take SOURCE COPY LIMIT [SHA256]: read a regular file once and check it. An
# empty digest is a failed lookup, not a request to skip the check.
take() {
    if [ "$#" -gt 3 ]; then
        [ -n "$4" ] || proof_die "no digest for ${1##*/}"
        proof_archive read "$1" "$3" "$4" >"$2" || exit 1
    else proof_archive read "$1" "$3" >"$2" || exit 1
    fi
    [ ! -s "$2" ] || return 0
    nothing=e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
    [ ! -s "$1" ] && [ "${4:-$nothing}" = "$nothing" ] || proof_die "no copy of ${1##*/}"
}
