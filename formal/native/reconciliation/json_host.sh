# jq for the packet and dispatch drivers. packet_host.sh and dispatch_host.sh
# source this file. Set `work` to the private folder before the first call.
#
# Each request of these drivers has an answer. A jq that ends with status 0
# and prints nothing has failed, and a loop over its empty list would skip
# every check. The shell also ignores a failure inside an argument or a here
# document. The mark $work/broken then ends the run before it publishes or
# succeeds.
#
# `command jq` would replace a background shell of bash 3.2 instead of
# returning to it, so call the program by its path.
unset -f jq 2>/dev/null || :
if ! json_program=$(command -v jq); then echo 'requires jq' >&2; exit 1; fi
jq() {
    json_answer=$(mktemp "$work/json.XXXXXXXX") || exit 1
    json_code=0
    "$json_program" "$@" >"$json_answer" || json_code=$?
    if [ "$json_code" = 0 ] && [ ! -s "$json_answer" ]; then json_fail 'no answer from jq'; fi
    # Status 1 is the negative answer of jq -e.
    [ "$json_code" -le 1 ] || : >"$work/broken"
    cat "$json_answer" || json_fail 'cannot store the answer of jq'
    rm "$json_answer" || exit 1
    return "$json_code"
}
json_fail() {
    : >"$work/broken"
    printf '%s\n' "$1" >&2
    exit 1
}

# json_number FILTER FILE prints a count. Assign it to a variable.
json_number() {
    json_count=$(jq "$@") || exit 1
    case $json_count in '' | *[!0-9]*) json_fail 'no count from jq' ;; esac
    printf '%s\n' "$json_count"
}
