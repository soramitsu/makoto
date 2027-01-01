# A program that ends with status 0 and prints nothing has failed. The
# Python drivers refused it in run_checker of core_binding.py. proof_call,
# proof_archive and take keep that rule in the shared hosts, and `answer`
# keeps it for a reader whose answer goes to a shell word, a pipe or
# /dev/null. Source this file after integrated_host.sh.
# shellcheck shell=sh
#
#   answer PACKAGE ARGUMENT...  print the answer of a reader, never an empty one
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
